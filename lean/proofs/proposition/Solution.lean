import Target

/- An equal-size cosine-sine decomposition. Complete the nonzero normalized columns to a basis so that singular blocks require no genericity assumption. -/
open Matrix
open scoped ComplexConjugate
variable {J : Type} [Fintype J] [DecidableEq J]

abbrev SqP (I : Type) := Matrix I I ℂ
def uniP (A : SqP J) := Aᴴ * A = 1
theorem uniP.other {A : SqP J} (h : uniP A) : A * Aᴴ = 1 := mul_eq_one_comm.mp h
theorem uniP.adj {A : SqP J} (h : uniP A) : uniP Aᴴ := by
  unfold uniP; rw [conjTranspose_conjTranspose, h.other]
theorem uniP.mul {A B : SqP J} (h : uniP A) (g : uniP B) : uniP (A * B) := by
  unfold uniP
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc Aᴴ, show Aᴴ * A = 1 from h, one_mul]
  exact g

def offP (A : SqP J) := ∀ i j, i ≠ j → A i j = 0

theorem colSplitP (A : SqP J) (h : offP (Aᴴ * A)) :
    ∃ L : SqP J, uniP L ∧ ∃ d : J → ℂ, Lᴴ * A = diagonal d := by
  classical
  let v : J → EuclideanSpace ℂ J := fun i => WithLp.toLp 2 (A.col i)
  have ip (i j : J) : inner ℂ (v i) (v j) = (Aᴴ * A) i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  let s := {i | v i ≠ 0}
  let w := fun i => (‖v i‖ : ℂ)⁻¹ • v i
  have ow : Orthonormal ℂ (s.domRestrict w) := by
    constructor
    · intro i
      change ‖(‖v i.val‖ : ℂ)⁻¹ • v i.val‖ = 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr i.property)]
    · intro i j hij
      change inner ℂ (w i.val) (w j.val) = 0
      simp only [w, inner_smul_left, inner_smul_right, ip, h _ _ (fun he => hij (Subtype.ext he)),
        mul_zero]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := J)) ow
  let L := Matrix.of fun i j => b j i
  have hc (i j : J) : inner ℂ (b i) (b j) = (Lᴴ * L) i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  have hu : uniP L := by
    unfold uniP
    ext i j
    rw [← hc, orthonormal_iff_ite.mp b.orthonormal, one_apply]
  refine ⟨L,hu,fun i => (‖v i‖ : ℂ), ?_⟩
  have hv (i : J) : v i = (‖v i‖ : ℂ) • b i := by
    by_cases hz : v i = 0
    · simp [hz]
    rw [hb i hz]
    exact (smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr hz : (‖v i‖ : ℂ) ≠ 0) _).symm
  have ha : A = L * diagonal (fun i => (‖v i‖ : ℂ)) := by
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrArg (fun u : EuclideanSpace ℂ J => u i) (hv j)
  rw [ha, ← mul_assoc, show Lᴴ * L = 1 from hu, one_mul]

theorem colPairP (A C : SqP J) (h : Aᴴ * A + Cᴴ * C = 1) :
    ∃ W L M : SqP J, uniP W ∧ uniP L ∧ uniP M ∧
      ∃ a c : J → ℂ, Lᴴ * (A * W) = diagonal a ∧ Mᴴ * (C * W) = diagonal c := by
  let g := isHermitian_conjTranspose_mul_self A
  let W : SqP J := g.eigenvectorUnitary
  have uw : uniP W := g.eigenvectorUnitary.property.1
  have hw : Wᴴ * W = 1 := uw
  have e : Aᴴ * A = W * diagonal (RCLike.ofReal ∘ g.eigenvalues) * Wᴴ := g.spectral_theorem
  have ea : offP ((A*W)ᴴ * (A*W)) := by
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc Aᴴ, e, mul_assoc _ Wᴴ, hw, mul_one,
      ← mul_assoc, hw, one_mul]
    exact fun _ _ hij => diagonal_apply_ne _ hij
  have ec : offP ((C*W)ᴴ * (C*W)) := by
    have eh : (A*W)ᴴ * (A*W) + (C*W)ᴴ * (C*W) = 1 := by
      rw [conjTranspose_mul, conjTranspose_mul, mul_assoc, ← mul_assoc Aᴴ,
        mul_assoc Wᴴ Cᴴ, ← mul_assoc Cᴴ, ← mul_add, ← add_mul, h, one_mul, hw]
    intro i j hij
    simpa only [Matrix.add_apply, ea i j hij, zero_add, one_apply, hij, ite_false] using congrArg (fun T : SqP J => T i j) eh
  obtain ⟨L,ul,a,ha⟩ := colSplitP _ ea
  obtain ⟨M,um,c,hc⟩ := colSplitP _ ec
  exact ⟨W,L,M,uw,ul,um,a,c,ha,hc⟩

def blockP (L M : SqP J) := fromBlocks L 0 0 M
theorem blockUniP {L M : SqP J} (h : uniP L) (g : uniP M) : uniP (blockP L M) := by
  unfold uniP blockP
  rw [fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [show Lᴴ*L=1 from h, show Mᴴ*M=1 from g, fromBlocks_one]

theorem leftRelP {A B C D : SqP J} (h : uniP (fromBlocks A B C D)) :
    Aᴴ*A + Cᴴ*C = 1 ∧ Aᴴ*B + Cᴴ*D = 0 := by
  unfold uniP at h
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h
  exact ⟨h.1,h.2.1⟩

def middleP (a c : J → ℂ) :=
  fromBlocks (diagonal a) (-diagonal (star c)) (diagonal c) (diagonal (star a))

theorem midUniP {a c : J → ℂ} (h : (diagonal a)ᴴ * diagonal a + (diagonal c)ᴴ * diagonal c = 1) :
    uniP (middleP a c) := by
  rw [diagonal_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal] at h
  unfold uniP middleP
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  simp only [conjTranspose_neg, diagonal_conjTranspose, star_star, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, diagonal_mul_diagonal]
  refine ⟨h, ?_, ?_, ?_⟩
  · simp [mul_comm]
  · simp [mul_comm]
  · simpa only [mul_comm, add_comm] using h

theorem midP {a c : J → ℂ} {B D : SqP J}
    (h : uniP (fromBlocks (diagonal a) B (diagonal c) D)) :
    uniP (middleP a c) ∧ ∃ V : SqP J, uniP V ∧
      fromBlocks (diagonal a) B (diagonal c) D = middleP a c * blockP 1 V := by
  obtain ⟨e,f⟩ := leftRelP h
  have um := midUniP e
  refine ⟨um, ?_⟩
  let V := (-diagonal (star c))ᴴ * B + (diagonal (star a))ᴴ * D
  have q : (middleP a c)ᴴ * fromBlocks (diagonal a) B (diagonal c) D = blockP 1 V := by
    unfold middleP blockP
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_inj]
    refine ⟨e, f, ?_, rfl⟩
    simp [diagonal_mul_diagonal, mul_comm]
  have uq := um.adj.mul h
  rw [q] at uq
  unfold blockP uniP at uq
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at uq
  refine ⟨V, by simpa [uniP] using uq.2.2.2, ?_⟩
  rw [← q, ← mul_assoc, um.other, one_mul]

theorem splitP (U : SqP (J ⊕ J)) (hu : uniP U) :
    ∃ (L M R S : SqP J) (a c : J → ℂ), uniP L ∧ uniP M ∧ uniP R ∧ uniP S ∧
    uniP (middleP a c) ∧ U = blockP L M * middleP a c * blockP R S := by
  have hex : ∃ A B C D : SqP J, fromBlocks A B C D = U :=
    ⟨_,_,_,_,fromBlocks_toBlocks U⟩
  obtain ⟨A,B,C,D,e⟩ := hex
  rw [← e] at hu ⊢
  obtain ⟨W,L,M,uw,ul,um,a,c,ea,ec⟩ := colPairP _ _ (leftRelP hu).1
  have ulm := blockUniP ul um
  have u1 : uniP (1 : SqP J) := by simp [uniP]
  have uw1 := blockUniP uw u1
  have eq : (blockP L M)ᴴ * (fromBlocks A B C D * blockP W 1) =
      fromBlocks (diagonal a) (Lᴴ * B) (diagonal c) (Mᴴ * D) := by
    simp [blockP, fromBlocks_conjTranspose, fromBlocks_multiply, ea, ec]
  have hz := ulm.adj.mul (hu.mul uw1)
  rw [eq] at hz
  obtain ⟨uac,V,uv,hv⟩ := midP hz
  refine ⟨L,M,Wᴴ,V,a,c,ul,um,uw.adj,uv,uac,?_⟩
  have last : blockP Wᴴ V = blockP 1 V * (blockP W 1)ᴴ := by
    simp [blockP, fromBlocks_conjTranspose, fromBlocks_multiply]
  rw [last, ← mul_assoc, mul_assoc (blockP L M), ← hv, ← eq, ← mul_assoc, ulm.other, one_mul,
    mul_assoc, uw1.other, mul_one]

/- Apply this factorization in disjoint blocks. The row and column identifications can differ. -/
open Matrix
variable {ι ν κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  [Fintype κ] [DecidableEq κ]

def packP (e f : ν × κ ≃ ι) (A : κ → SqP ν) : SqP ι :=
  (blockDiagonal A).submatrix e.symm f.symm

omit [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype κ] in
theorem pack_entryP (e f : ν × κ ≃ ι) (A : κ → SqP ν) (i j : ν) (q r : κ) :
    packP e f A (e (i,q)) (f (j,r)) = if q = r then A q i j else 0 := by
  by_cases h : q = r
  · subst r; simp [packP, blockDiagonal_apply_eq]
  · simp [packP, h, blockDiagonal_apply_ne _ _ _ h]

omit [DecidableEq ι] [DecidableEq ν] in
theorem pack_mulP (e f g : ν × κ ≃ ι) (A B : κ → SqP ν) :
    packP e f A * packP f g B = packP e g (fun q => A q * B q) := by
  unfold packP
  rw [submatrix_mul_equiv, ← blockDiagonal_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype κ] in
theorem pack_adjP (e f : ν × κ ≃ ι) (A : κ → SqP ν) :
    (packP e f A)ᴴ = packP f e (fun q => (A q)ᴴ) := by
  ext i j
  obtain ⟨⟨i,q⟩,rfl⟩ := f.surjective i
  obtain ⟨⟨j,r⟩,rfl⟩ := e.surjective j
  rw [conjTranspose_apply, pack_entryP, pack_entryP]
  by_cases h : q = r
  · subst r; simp
  · simp [h, Ne.symm h]

theorem pack_uniP (e f : ν × κ ≃ ι) (A : κ → SqP ν) :
    uniP (packP e f A) ↔ ∀ q, uniP (A q) := by
  unfold uniP
  rw [pack_adjP, pack_mulP]
  constructor
  · intro h q
    ext i j
    have h' := congrArg (fun T : SqP ι => T (f (i,q)) (f (j,q))) h
    simpa [pack_entryP, one_apply] using h'
  · intro h
    simp only [h]
    exact (congrArg (fun T : SqP (ν × κ) => T.submatrix f.symm f.symm)
      (blockDiagonal_one (o := κ) (m := ν) (α := ℂ))).trans (submatrix_one_equiv _)

omit [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype κ] in
theorem pack_outP (e f : ν × κ ≃ ι) (U : SqP ι)
    (h : ∀ (i j : ν) (q r : κ), q ≠ r → U (e (i,q)) (f (j,r)) = 0) :
    ∃ A : κ → SqP ν, U = packP e f A := by
  refine ⟨fun q => Matrix.of fun i j => U (e (i,q)) (f (j,q)), ?_⟩
  ext x y
  obtain ⟨⟨i,q⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,r⟩,rfl⟩ := f.surjective y
  rw [pack_entryP]
  split_ifs with g
  · rw [g]; rfl
  exact h _ _ _ _ g

def sideP {Y : Type} (x : Y ⊕ Y) : Bool := x.elim (fun _ => false) (fun _ => true)
def valP {Y : Type} (x : Y ⊕ Y) : Y := x.elim id id

theorem splitSparseP (A : SqP (ν ⊕ ν)) (ha : uniP A) :
    ∃ L M R : SqP (ν ⊕ ν), uniP L ∧ uniP M ∧ uniP R ∧ A = L * M * R ∧
      (∀ i j, L i j ≠ 0 → sideP i = sideP j) ∧
      (∀ i j, M i j ≠ 0 → valP i = valP j) ∧
      (∀ i j, R i j ≠ 0 → sideP i = sideP j) := by
  obtain ⟨L,T,R,S,a,c,hL,hT,hR,hS,hM,e⟩ := splitP A ha
  refine ⟨_, _, _, blockUniP hL hT, hM, blockUniP hR hS, e, ?_, ?_, ?_⟩
  · rintro (i|i) (j|j) <;> simp [blockP,sideP]
  · rintro (i|i) (j|j) h <;> by_contra g <;> apply h <;>
      simp [middleP, diagonal_apply_ne _ (show i ≠ j from g)]
  · rintro (i|i) (j|j) <;> simp [blockP,sideP]

def hasP (D : ι → ι → Prop) (A : SqP ι) : Prop := ∀ i j, A i j ≠ 0 → D i j

omit [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype κ] in
theorem pack_hasP (e f : ν × κ ≃ ι) (A : κ → SqP ν) (D : ι → ι → Prop)
    (h : ∀ i j q, A q i j ≠ 0 → D (e (i,q)) (f (j,q))) : hasP D (packP e f A) := by
  intro x y
  obtain ⟨⟨i,q⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,r⟩,rfl⟩ := f.surjective y
  rw [pack_entryP]
  by_cases g : q = r
  · subst r; simpa using h i j q
  simp [g]

theorem threeP (e f : (ν ⊕ ν) × κ ≃ ι) (U : SqP ι) (hu : uniP U)
    (h : ∀ i j q r, q ≠ r → U (e (i,q)) (f (j,r)) = 0)
    (A B C : ι → ι → Prop)
    (ha : ∀ i j q, sideP i = sideP j → A (e (i,q)) (e (j,q)))
    (hb : ∀ i j q, valP i = valP j → B (e (i,q)) (f (j,q)))
    (hc : ∀ i j q, sideP i = sideP j → C (f (i,q)) (f (j,q))) :
    ∃ L M R, uniP L ∧ uniP M ∧ uniP R ∧ U = L * M * R ∧ hasP A L ∧ hasP B M ∧ hasP C R := by
  obtain ⟨T,rfl⟩ := pack_outP e f U h
  choose L M R ul um ur eq al bm cr using fun q => splitSparseP (T q) ((pack_uniP e f T).mp hu q)
  refine ⟨_,_,_,(pack_uniP e e _).mpr ul, (pack_uniP e f _).mpr um, (pack_uniP f f _).mpr ur,
    ?_, pack_hasP _ _ _ _ (fun i j q g => ha i j q (al q i j g)),
    pack_hasP _ _ _ _ (fun i j q g => hb i j q (bm q i j g)),
    pack_hasP _ _ _ _ (fun i j q g => hc i j q (cr q i j g))⟩
  rw [pack_mulP, pack_mulP, ← funext eq]

/- Write H + span(a,b) in four cosets of H. The outer factors can move by H + span(a) and H + span(b). The middle factor can move by H + span(a+b). -/
open Matrix
abbrev BP (n : ℕ) := Fin n → Fin 2
variable {n : ℕ}

theorem twiceP (x : BP n) : x + x = 0 := by
  funext i
  exact (show ∀ a : Fin 2, a+a=0 by decide) _
theorem dropP (x y : BP n) : x+y+y=x := by rw [add_assoc, twiceP, add_zero]
theorem minusP (x : BP n) : -x = x := neg_eq_of_add_eq_zero_left (twiceP x)
theorem jumpP (x y a b : BP n) (h : x+a=y+b) : x+y=a+b := by
  calc
    x+y = x+a+(a+y) := by rw [← add_assoc,dropP]
    _ = y+b+(a+y) := by rw [h]
    _ = a+b := by rw [add_comm a y,add_add_add_comm,twiceP,zero_add,add_comm]

def plusP (V : AddSubgroup (BP n)) (a : BP n) : AddSubgroup (BP n) where
  carrier := {x | x ∈ V ∨ x+a ∈ V}
  zero_mem' := Or.inl V.zero_mem
  neg_mem' := by intro x h; rwa [minusP]
  add_mem' := by
    rintro x y (hx|hx) (hy|hy)
    · exact Or.inl (V.add_mem hx hy)
    · exact Or.inr (by rw [add_assoc]; exact V.add_mem hx hy)
    · exact Or.inr (by rw [add_right_comm]; exact V.add_mem hx hy)
    · exact Or.inl (by simpa [add_add_add_comm x a y a, twiceP] using V.add_mem hx hy)

theorem plus_iffP {V : AddSubgroup (BP n)} {a x : BP n} :
    x ∈ plusP V a ↔ x ∈ V ∨ x+a ∈ V := Iff.rfl
theorem plus_leP (V : AddSubgroup (BP n)) (a : BP n) : V ≤ plusP V a := fun _ h => Or.inl h
theorem plus_inP (V : AddSubgroup (BP n)) (a : BP n) : a ∈ plusP V a :=
  Or.inr (by rw [twiceP]; exact V.zero_mem)

def addrP {V : AddSubgroup (BP n)} (a : BP n) (i : V ⊕ V) : BP n :=
  i.elim Subtype.val (fun y => y.val + a)

theorem addr_eqP (V : AddSubgroup (BP n)) (a : BP n) (ha : a ∉ V) :
    ∃ e : (V ⊕ V) ≃ ↥(plusP V a), ∀ i, (e i).val = addrP a i := by
  have hm (i : V ⊕ V) : addrP a i ∈ plusP V a := by
    rcases i with i|i
    · exact Or.inl i.property
    · exact Or.inr (show i.val+a+a ∈ V by rw [dropP]; exact i.property)
  let f := fun i => (⟨_,hm i⟩ : ↥(plusP V a))
  have dis (i j : V) (h : i.val = j.val+a) : False := by
    apply ha
    have g := V.add_mem i.property j.property
    rwa [h, add_right_comm, twiceP, zero_add] at g
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) h <;> have u := congrArg Subtype.val h
    · exact congrArg Sum.inl (Subtype.ext u)
    · exact (dis i j u).elim
    · exact (dis j i u.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (add_right_cancel (show i.val+a=j.val+a from u)))
  have sur : Function.Surjective f := by
    rintro ⟨x,h|h⟩
    · exact ⟨.inl ⟨x,h⟩,rfl⟩
    · exact ⟨.inr ⟨x+a,h⟩,Subtype.ext (dropP x a)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩, fun _ => rfl⟩

theorem repP (V : AddSubgroup (BP n)) :
    ∃ (e : V × (BP n ⧸ V) ≃ BP n) (r : BP n ⧸ V → BP n),
      (∀ x q, e (x,q) = x.val + r q) ∧ (∀ q, (r q : BP n ⧸ V) = q) := by
  let r (q : BP n ⧸ V) : BP n := Quotient.out q
  have hr (q : BP n ⧸ V) : (r q : BP n ⧸ V) = q := Quotient.out_eq _
  let f := fun z : V × (BP n ⧸ V) => z.1.val + r z.2
  have hf (x : V) (q : BP n ⧸ V) : (f (x,q) : BP n ⧸ V) = q := by
    change ((x.val + r q : BP n) : BP n ⧸ V) = q
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr x.property, zero_add, hr]
  have hi : Function.Injective f := by
    rintro ⟨x,q⟩ ⟨y,s⟩ h
    have g := (hf x q).symm.trans ((congrArg (fun z : BP n => (z : BP n ⧸ V)) h).trans (hf y s))
    subst s
    exact Prod.ext (Subtype.ext (add_right_cancel (show x.val+r q = y.val+r q from h))) rfl
  have hs : Function.Surjective f := by
    intro x
    let q : BP n ⧸ V := x
    have g : x - r q ∈ V := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      rw [QuotientAddGroup.mk_sub, hr]
      exact sub_self _
    exact ⟨(⟨_,g⟩,q), sub_add_cancel _ _⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩, r, fun _ _ => rfl, hr⟩

def laneP (H : AddSubgroup (BP n)) (a d : BP n) (i : (H ⊕ H) ⊕ (H ⊕ H)) : BP n :=
  addrP a (valP i) + if sideP i then d else 0

theorem lane_eqP (H W : AddSubgroup (BP n)) (a d : BP n)
    (ha : a ∉ H) (hd : d ∉ plusP H a) (hw : plusP (plusP H a) d = W) :
    ∃ e : ((H ⊕ H) ⊕ (H ⊕ H)) ≃ W, ∀ i, (e i).val = laneP H a d i := by
  subst W
  obtain ⟨f,hf⟩ := addr_eqP H a ha
  obtain ⟨g,hg⟩ := addr_eqP _ d hd
  refine ⟨(Equiv.sumCongr f f).trans g, ?_⟩
  rintro (i|i) <;> simp [laneP, sideP, valP, hg, addrP, hf]

def onP (V : AddSubgroup (BP n)) (x y : BP n) := x+y ∈ V
def bandP (V : AddSubgroup (BP n)) (A : SqP (BP n)) := uniP A ∧ hasP (onP V) A
theorem bandP.mul {V : AddSubgroup (BP n)} {A B : SqP (BP n)} (h : bandP V A)
    (g : bandP V B) : bandP V (A*B) := by
  refine ⟨h.1.mul g.1, ?_⟩
  intro i j hij
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ k, A i k * B k j ≠ 0 from hij)
  have e := V.add_mem (h.2 _ _ (left_ne_zero_of_mul hk)) (g.2 _ _ (right_ne_zero_of_mul hk))
  rwa [← add_assoc, dropP] at e
theorem bandP.up {V W : AddSubgroup (BP n)} {A : SqP (BP n)} (h : bandP V A)
    (g : V ≤ W) : bandP W A := ⟨h.1, fun i j hij => g (h.2 i j hij)⟩

theorem plus_commP (H : AddSubgroup (BP n)) (a b : BP n) :
    plusP (plusP H a) b = plusP (plusP H b) a := by
  ext x
  simp only [plus_iffP, add_right_comm x b a]
  tauto
theorem plus_changeP (V : AddSubgroup (BP n)) (a b : BP n) (h : a ∈ V) :
    plusP V (a+b) = plusP V b := by
  ext x
  simp only [plus_iffP, ← add_assoc, add_right_comm x a b]
  have e : x+b+a ∈ V ↔ x+b ∈ V :=
    ⟨fun g => by simpa only [dropP] using V.add_mem g h, fun g => V.add_mem g h⟩
  rw [e]

theorem lane_sideP {H : AddSubgroup (BP n)} {a d : BP n}
    {i j : (H ⊕ H) ⊕ (H ⊕ H)} (h : sideP i = sideP j) :
    laneP H a d i + laneP H a d j ∈ plusP H a := by
  have g (k : H ⊕ H) : addrP a k ∈ plusP H a := by
    rcases k with k|k
    · exact Or.inl k.property
    · exact Or.inr (show k.val+a+a ∈ H by rw [dropP]; exact k.property)
  rw [laneP, laneP, h, add_add_add_comm, twiceP, add_zero]
  exact (plusP H a).add_mem (g _) (g _)

theorem lane_midP {H : AddSubgroup (BP n)} {a b : BP n}
    {i j : (H ⊕ H) ⊕ (H ⊕ H)} (h : valP i = valP j) :
    laneP H a (a+b) i + laneP H b (a+b) j ∈ plusP H (a+b) := by
  let W := plusP H (a+b)
  have g (u : Bool) : (if u then a+b else 0) ∈ W := by
    cases u
    · exact W.zero_mem
    · exact plus_inP _ _
  have f (x : H ⊕ H) : addrP a x + addrP b x ∈ W := by
    rcases x with x|x
    · exact (show x.val+x.val ∈ W by rw [twiceP]; exact W.zero_mem)
    · change x.val+a+(x.val+b) ∈ W
      rw [add_add_add_comm,twiceP,zero_add]
      exact plus_inP _ _
  rw [laneP, laneP, h, add_add_add_comm]
  exact W.add_mem (f _) (W.add_mem (g _) (g _))

theorem coset_splitP (H : AddSubgroup (BP n)) (a b : BP n)
    (ha : a ∉ H) (hb : b ∉ plusP H a) (U : SqP (BP n)) (hu : bandP (plusP (plusP H a) b) U) :
    ∃ L M R, bandP (plusP H a) L ∧ bandP (plusP H (a+b)) M ∧ bandP (plusP H b) R ∧
      U = L * M * R := by
  classical
  let W := plusP (plusP H a) b
  have hb' : b ∉ H := fun h => hb (Or.inl h)
  have hab : a+b ∉ H := by intro h; exact hb (Or.inr (add_comm a b ▸ h))
  have d : a+b ∉ plusP H a := by
    rw [plus_iffP, add_right_comm, twiceP, zero_add]; tauto
  have d' : a+b ∉ plusP H b := by rw [plus_iffP, dropP]; tauto
  have eq : plusP (plusP H b) (a+b) = W := by
    rw [add_comm a b, plus_changeP _ _ _ (plus_inP H b), plus_commP]
  obtain ⟨f,hf⟩ := lane_eqP H W a (a+b) ha d (plus_changeP _ _ _ (plus_inP H a))
  obtain ⟨g,hg⟩ := lane_eqP H W b (a+b) hb' d' eq
  obtain ⟨r,t,hr,ht⟩ := repP W
  let e := (Equiv.prodCongr f (Equiv.refl _)).trans r
  let l := (Equiv.prodCongr g (Equiv.refl _)).trans r
  have he (i q) : e (i,q) = laneP H a (a+b) i + t q := (hr (f i) q).trans (by rw [hf])
  have hl (i q) : l (i,q) = laneP H b (a+b) i + t q := (hr (g i) q).trans (by rw [hg])
  have hp (x : W) q : (r (x,q) : BP n ⧸ W) = q := by
    rw [hr, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr x.property, zero_add, ht]
  have h i j q s (ne : q ≠ s) : U (e (i,q)) (l (j,s)) = 0 := by
    by_contra nz
    have hm : r (f i,q) - r (g j,s) ∈ W := by rw [sub_eq_add_neg,minusP]; exact hu.2 _ _ nz
    have hq := (QuotientAddGroup.eq_zero_iff _).mpr hm
    rw [QuotientAddGroup.mk_sub, hp, hp, sub_eq_zero] at hq
    exact ne hq
  obtain ⟨L,M,R,u,v,w,hU,hL,hM,hR⟩ := threeP e l U hu.1 h (onP (plusP H a))
    (onP (plusP H (a+b))) (onP (plusP H b))
    (by intro i j q z; rw [onP, he, he, add_add_add_comm, twiceP, add_zero]; exact lane_sideP z)
    (by intro i j q z; rw [onP, he, hl, add_add_add_comm, twiceP, add_zero]; exact lane_midP z)
    (by intro i j q z; rw [onP, hl, hl, add_add_add_comm, twiceP, add_zero]; exact lane_sideP z)
  exact ⟨L,M,R,⟨u,hL⟩,⟨v,hM⟩,⟨w,hR⟩,hU⟩

/- Recurse on the binary subgroups. A route uses each label over the indicated shifts exactly once, with a residual unitary in the smaller subgroup. -/
open Matrix
open scoped Pointwise

abbrev LabP (n : ℕ) := BP n × BP n
abbrev GateP (n : ℕ) := LabP n → Set (SqP (BP n))

def useP (G : GateP n) (l : List (LabP n)) : Set (SqP (BP n)) := (l.map G).prod

theorem use_appendP (G : GateP n) (l r : List (LabP n)) :
    useP G (l++r) = useP G l * useP G r := by simp [useP]

def exactP {X : Type} (S : X → Prop) (l : List X) :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ S x
theorem exact_joinP {X : Type} {S T U : X → Prop} {l r : List X} (h : exactP S l)
    (g : exactP T r) (d : ∀ x, S x → T x → False) (u : ∀ x, U x ↔ S x ∨ T x) :
    exactP U (l++r) := by
  refine ⟨List.nodup_append.mpr ⟨h.1,g.1,?_⟩, fun x => by rw [List.mem_append, h.2, g.2, u]⟩
  intro x hl y hr he
  subst y
  exact d x ((h.2 x).mp hl) ((g.2 x).mp hr)

def routeP (G : GateP n) (V W : AddSubgroup (BP n)) (S : BP n → Prop) :=
  ∃ l, exactP (fun p : LabP n => S p.1) l ∧
    ∀ U, bandP W U → ∃ D T, bandP V D ∧ T ∈ useP G l ∧ U = D * T

theorem splitSubP {V : AddSubgroup (BP n)} (h : V ≠ ⊥) :
    ∃ H : AddSubgroup (BP n), H < V ∧ ∃ a, a ∉ H ∧ V = plusP H a := by
  obtain ⟨⟨a,ha⟩,hn⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero.mp h)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show a ≠ 0 from fun g => hn (Subtype.ext g))
  let H : AddSubgroup (BP n) :=
    { carrier := {x | x ∈ V ∧ x i = 0}
      zero_mem' := ⟨V.zero_mem,rfl⟩
      add_mem' := by
        rintro x y ⟨hx,g⟩ ⟨hy,k⟩; exact ⟨V.add_mem hx hy, by simp [g,k]⟩
      neg_mem' := by intro x hx; rwa [minusP] }
  have na : a ∉ H := fun g => hi g.2
  refine ⟨H,lt_of_le_not_ge (fun _ hx => hx.1) (fun he => na (he ha)),a,na,?_⟩
  ext x
  rw [plus_iffP]
  constructor
  · intro hx
    by_cases g : x i = 0
    · exact Or.inl ⟨hx,g⟩
    · exact Or.inr ⟨V.add_mem hx ha,
        (show ∀ u v : Fin 2, u ≠ 0 → v ≠ 0 → u+v=0 by decide) _ _ g hi⟩
  · rintro (g|g)
    · exact g.1
    simpa only [dropP] using V.add_mem g.1 ha

theorem cosetRouteP (G : GateP n)
    (seed : ∀ b, b ≠ 0 → routeP G ⊥ (plusP ⊥ b) (fun x => x = b))
    (V : AddSubgroup (BP n)) (b : BP n) (hb : b ∉ V) :
    routeP G V (plusP V b) (fun x => x+b ∈ V) := by
  induction V using WellFoundedLT.induction generalizing b with
  | ind V ih =>
    by_cases g : V = ⊥
    · subst V
      have hx : (fun x => x+b ∈ (⊥ : AddSubgroup (BP n))) = (fun x => x = b) := by
        ext x
        simp only [AddSubgroup.mem_bot, add_eq_zero_iff_eq_neg, minusP]
      rw [hx]
      exact seed b (by simpa using hb)
    obtain ⟨H,lt,a,ha,hV⟩ := splitSubP g
    obtain ⟨l,hl,gl⟩ := ih H lt (a+b) (by
      intro h; apply hb; rw [hV, plus_iffP, add_comm b a]; exact Or.inr h)
    obtain ⟨r,hr,gr⟩ := ih H lt b (fun h => hb (lt.le h))
    subst V
    refine ⟨l++r, exact_joinP hl hr ?_ ?_, ?_⟩
    · intro x h k
      apply ha
      change x.1+(a+b) ∈ H at h
      change x.1+b ∈ H at k
      rw [add_comm a b, ← add_assoc] at h
      simpa only [add_comm (x.1+b) a,dropP] using H.add_mem h k
    · intro x
      change x.1+b ∈ plusP H a ↔ x.1+(a+b) ∈ H ∨ x.1+b ∈ H
      rw [plus_iffP, add_assoc, add_comm b a, or_comm]
    intro U hu
    obtain ⟨L,M,R,hL,hM,hR,rfl⟩ := coset_splitP H a b ha hb U hu
    obtain ⟨D,T,hD,hT,rfl⟩ := gr R hR
    obtain ⟨F,P,hF,hP,eq⟩ := gl _ (hM.mul (hD.up (plus_leP _ _)))
    refine ⟨_,P*T,hL.mul (hF.up (plus_leP H a)),?_,?_⟩
    · rw [use_appendP]; exact Set.mul_mem_mul hP hT
    rw [← mul_assoc, mul_assoc L M D, eq, ← mul_assoc, mul_assoc]

theorem fullRouteP (G : GateP n)
    (seed : ∀ b, b ≠ 0 → routeP G ⊥ (plusP ⊥ b) (fun x => x = b))
    (V : AddSubgroup (BP n)) : routeP G ⊥ V (fun x => x ∈ V ∧ x ≠ 0) := by
  induction V using WellFoundedLT.induction with
  | ind V ih =>
    by_cases g : V = ⊥
    · subst V
      refine ⟨[], ⟨by simp, by simp⟩, fun U h => ⟨U,1,h,by simp [useP],by simp⟩⟩
    obtain ⟨H,lt,a,ha,hV⟩ := splitSubP g
    obtain ⟨l,hl,gl⟩ := ih H lt
    obtain ⟨r,hr,gr⟩ := cosetRouteP G seed H a ha
    subst V
    refine ⟨l++r, exact_joinP hl hr ?_ ?_, ?_⟩
    · intro x h k
      apply ha
      have g := H.add_mem h.1 k
      rwa [← add_assoc,twiceP,zero_add] at g
    · intro x
      have hn : x.1+a ∈ H → x.1 ≠ 0 := by intro g e; apply ha; simpa [e] using g
      change (x.1 ∈ plusP H a ∧ x.1 ≠ 0) ↔ (x.1 ∈ H ∧ x.1 ≠ 0) ∨ x.1+a ∈ H
      rw [plus_iffP]
      tauto
    intro U hU
    obtain ⟨D,T,hD,hT,rfl⟩ := gr U hU
    obtain ⟨F,P,hF,hP,rfl⟩ := gl D hD
    refine ⟨F,P*T,hF,?_,mul_assoc _ _ _⟩
    rw [use_appendP]; exact Set.mul_mem_mul hP hT

/- Walsh inversion. A prescribed parity under translation by a selects precisely the phase labels with the corresponding dot product. -/
open Matrix
open scoped Pointwise

def bitSignP (x : Fin 2) : ℝ := if x = 0 then 1 else -1
def dotP (x y : BP n) : Fin 2 := ∑ i, x i * y i
def chiP (x y : BP n) : ℝ := bitSignP (dotP x y)
theorem chi_zeroP (x : BP n) : chiP x 0 = 1 := by simp [chiP,dotP,bitSignP]
theorem chi_symP (x y : BP n) : chiP x y = chiP y x := by simp [chiP,dotP,mul_comm]
theorem sign_mulP (a b : Fin 2) : bitSignP (a+b) = bitSignP a * bitSignP b := by
  fin_cases a <;> fin_cases b <;> norm_num [bitSignP]
theorem chi_addP (x y z : BP n) : chiP x (y+z) = chiP x y * chiP x z := by
  simp [chiP,dotP,mul_add,Finset.sum_add_distrib,sign_mulP]
theorem chi_sqP (x y : BP n) : chiP x y * chiP x y = 1 := by
  rw [← chi_addP,twiceP,chi_zeroP]

theorem chi_sumP (x : BP n) :
    (∑ y, chiP x y) = if x = 0 then (Fintype.card (BP n) : ℝ) else 0 := by
  split_ifs with h
  · subst x; simp [show ∀ y : BP n, chiP 0 y = 1 from fun y => (chi_symP _ _).trans (chi_zeroP _)]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let t : BP n := Pi.single i 1
  have he : chiP x t = -1 := by
    change x i ≠ 0 at hi
    simp [t, chiP, dotP, Pi.single_apply, bitSignP, hi]
  have g := Equiv.sum_comp (Equiv.addRight t) (chiP x)
  simp only [Equiv.coe_addRight, chi_addP, he, mul_neg_one, Finset.sum_neg_distrib] at g
  linarith

noncomputable def walshP (f : BP n → ℝ) (b : BP n) :=
  (∑ y, f y * chiP y b) / (Fintype.card (BP n) : ℝ)

theorem invertP (f : BP n → ℝ) (x : BP n) :
    (∑ b, walshP f b * chiP x b) = f x := by
  have hn : (Fintype.card (BP n) : ℝ) ≠ 0 := by positivity
  have g (y : BP n) : ∑ b, f y * chiP y b * chiP x b =
      if y=x then f y * Fintype.card (BP n) else 0 := by
    have h (b : BP n) : chiP y b * chiP x b = chiP (y+x) b := by
      rw [chi_symP (y+x),chi_addP,chi_symP b y,chi_symP b x]
    simp only [mul_assoc,h,← Finset.mul_sum,chi_sumP,add_eq_zero_iff_eq_neg,minusP,mul_ite,mul_zero]
  simp only [walshP,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [g,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_div_cancel_right₀ _ hn]

theorem selectP (f : BP n → ℝ) (a : BP n) (s : Fin 2)
    (h : ∀ x, f (x+a) = bitSignP s * f x) (x : BP n) :
    (∑ b ∈ Finset.univ.filter (fun b => dotP a b = s), walshP f b * chiP x b) = f x := by
  rw [← invertP f x]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro b _ hb
  have he : bitSignP s * chiP a b = -1 := by
    have p : dotP a b ≠ s := fun g => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)
    change bitSignP s * bitSignP (dotP a b) = -1
    have e : ∀ u v : Fin 2, u ≠ v → bitSignP v * bitSignP u = -1 := by
      intro u v
      fin_cases u <;> fin_cases v <;> norm_num [bitSignP]
    exact e _ _ p
  have e (y : BP n) : f (y+a) * chiP (y+a) b = -(f y * chiP y b) := by
    rw [h,chi_symP (y+a),chi_addP,chi_symP b a,chi_symP b y,mul_comm (chiP y b),
      mul_mul_mul_comm,he,neg_one_mul]
  have z := Equiv.sum_comp (Equiv.addRight a) (fun y => f y * chiP y b)
  simp only [Equiv.coe_addRight,e,Finset.sum_neg_distrib] at z
  have u : (∑ y, f y * chiP y b) = 0 := by linarith
  simp [walshP,u]

theorem listUseP {J : Type} [Fintype J] [DecidableEq J] (G : GateP n) (a : BP n)
    (R : (J → ℝ) → SqP (BP n)) (h0 : R 0 = 1) (ha : ∀ x y, R (x+y) = R x * R y)
    (l : List (BP n)) (h : l.Nodup) (g : BP n → J → ℝ)
    (hg : ∀ b ∈ l, R (g b) ∈ G (a,b)) :
    R (fun x => ∑ b ∈ l.toFinset, g b x) ∈ useP G (l.map (fun b => (a,b))) := by
  induction l with
  | nil =>
    simp only [List.toFinset_nil, Finset.sum_empty, List.map_nil, useP, List.prod_nil]
    exact Set.mem_one.mpr h0
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.nodup_cons.mp h
    have hx : (fun x => ∑ c ∈ (b::l).toFinset, g c x) =
        g b + (fun x => ∑ c ∈ l.toFinset, g c x) := by
      funext x
      simp [Finset.sum_insert, hb]
    rw [hx,ha]
    simp only [List.map_cons,useP,List.prod_cons]
    exact Set.mul_mem_mul (hg b (by simp)) (ih hl (fun c hc => hg c (by simp [hc])))

/- Binary labels (a,b) encode flips and phases. Within a parity class, all rotations on a pair use the same axis up to sign. -/
open Matrix Complex
open scoped Pointwise

def letterP (a b : Fin 2) : Fin 4 := if a = 0 then (if b = 0 then 0 else 3)
  else if b = 0 then 1 else 2
def rawP (l : LabP n) : Fin n → Fin 4 := fun i => letterP (l.1 i) (l.2 i)

theorem raw_injP : Function.Injective (rawP (n:=n)) := by
  have g : ∀ a b c d, letterP a b = letterP c d → a = c ∧ b = d := by decide
  intro x y h
  exact Prod.ext (funext fun i => (g _ _ _ _ (congrFun h i)).1)
    (funext fun i => (g _ _ _ _ (congrFun h i)).2)
theorem raw_surP : Function.Surjective (rawP (n:=n)) := by
  have g : ∀ p : Fin 4, ∃ a b, letterP a b = p := by decide
  intro y
  choose a b h using fun i => g (y i)
  exact ⟨(a,b),funext h⟩

def cellP (p : Fin 4) (i j : Fin 2) : ℂ :=
  if p = 0 then
    if i = j then 1 else 0
  else if p = 1 then
    if i = j then 0 else 1
  else if p = 2 then
    if i = j then 0 else if i = 0 then -Complex.I else Complex.I
  else
    if i = j then (if i = 0 then 1 else -1) else 0

def wordP (l : LabP n) : SqP (BP n) :=
  Matrix.of fun i j => ∏ k, cellP (rawP l k) (i k) (j k)
noncomputable def rotP {Y : Type} [DecidableEq Y] (P : SqP Y) (t : ℝ) :=
  (Real.cos t : ℂ) • (1 : SqP Y) - (Real.sin t : ℂ) • (Complex.I • P)
noncomputable def gatesP (n : ℕ) : GateP n := fun l => Set.range (rotP (wordP l))

def unitP (k : Fin 2) := if k = 0 then (1 : ℂ) else Complex.I
def phaseP (a b : BP n) : ℂ := ∏ i, unitP (a i * b i)

theorem cell_eqP (a b i j : Fin 2) :
    cellP (letterP a b) i j =
      if i = j+a then unitP (a*b) * (bitSignP (j*b) : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [letterP,cellP,unitP,bitSignP,show (1 : Fin 2)+1=0 from rfl]

theorem bitProdP (s : Finset (Fin n)) (f : BP n) :
    (∏ i ∈ s, (bitSignP (f i) : ℂ)) = (bitSignP (∑ i ∈ s, f i) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [bitSignP]
  | @insert i s h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h,sign_mulP,Complex.ofReal_mul,ih]

theorem word_eqP (a b x y : BP n) :
    wordP (a,b) x y = if x = y+a then phaseP a b * (chiP y b : ℂ) else 0 := by
  change (∏ i, cellP (letterP (a i) (b i)) (x i) (y i)) = _
  split_ifs with h
  · subst x
    simp only [Pi.add_apply,cell_eqP,ite_true,Finset.prod_mul_distrib,bitProdP]
    rfl
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change x i ≠ y i + a i at hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [cell_eqP,ite_eq_right hi])

theorem phase_signP (a b : BP n) :
    phaseP a b = unitP (dotP a b) ∨ phaseP a b = -unitP (dotP a b) := by
  apply eq_or_eq_neg_of_sq_eq_sq
  have g (k : Fin 2) : unitP k ^ 2 = (bitSignP k : ℂ) := by
    fin_cases k <;> simp [unitP,bitSignP,Complex.I_sq]
  simp only [phaseP,← Finset.prod_pow,g,bitProdP,dotP]

theorem rot_entryP {Y : Type} [DecidableEq Y] (P : SqP Y) (t : ℝ) (i j : Y) :
    rotP P t i j = (Real.cos t : ℂ) * (if i=j then 1 else 0) -
      (Real.sin t : ℂ) * (Complex.I * P i j) := by
  simp [rotP, Matrix.one_apply]

theorem signed_cosP (x : ℝ) (s : Fin 2) :
    Real.cos (x * bitSignP s) = Real.cos x := by
  fin_cases s <;> simp [bitSignP]
theorem signed_sinP (x : ℝ) (s : Fin 2) :
    Real.sin (x * bitSignP s) = Real.sin x * bitSignP s := by
  fin_cases s <;> simp [bitSignP]

abbrev SmallP := SqP (Fin 2)
def axisP (s : Fin 2) : SmallP :=
  Matrix.of fun i j => if i=j then 0 else unitP s * (bitSignP (j*s) : ℂ)
noncomputable def turnP (s : Fin 2) (x : ℝ) := rotP (axisP s) x

theorem axis_sqP (s : Fin 2) : axisP s * axisP s = 1 := by
  ext i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, axisP, unitP, bitSignP,
      Complex.I_mul_I]

theorem turn_zeroP (s : Fin 2) : turnP s 0 = 1 := by simp [turnP,rotP]
theorem turn_addP (s : Fin 2) (x y : ℝ) : turnP s (x+y) = turnP s x * turnP s y := by
  unfold turnP rotP
  rw [Real.cos_add, Real.sin_add]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, sub_mul, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, axis_sqP, smul_smul,
    sub_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/- Right multiplication first makes the real part of the row cross term vanish, then zeros the off-diagonal entry. -/
open Matrix Complex
open scoped ComplexConjugate Real

theorem turn_adjP (s : Fin 2) (x : ℝ) : (turnP s x)ᴴ = turnP s (-x) := by
  have e : (axisP s)ᴴ = axisP s := by
    ext i j
    fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [axisP, unitP, bitSignP]
  simp [turnP,rotP,e, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem turn_uniP (s : Fin 2) (x : ℝ) : uniP (turnP s x) := by
  rw [uniP,turn_adjP, ← turn_addP, neg_add_cancel,turn_zeroP]

theorem turn_detP (s : Fin 2) (x : ℝ) : (turnP s x).det = 1 := by
  have h : (Real.sin x : ℂ)^2 + (Real.cos x : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq x
  rw [det_fin_two]
  fin_cases s <;> simp [turnP,rot_entryP,axisP,bitSignP,unitP,-Complex.ofReal_cos,-Complex.ofReal_sin] <;>
    ring_nf <;> try simp only [I_sq]
  all_goals linear_combination h

theorem firstAngleP (a b : ℂ) :
    ∃ t : ℝ, ((b * Real.cos t - a * Real.sin t) *
      conj (a * Real.cos t + b * Real.sin t)).re = 0 := by
  let f (t : ℝ) := ((b * Real.cos t - a * Real.sin t) *
      conj (a * Real.cos t + b * Real.sin t)).re
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = (b * conj a).re := by simp [f]
  have h1 : f (π/2) = -(b * conj a).re := by
    simp [f, Complex.mul_re]; ring
  rcases le_total (f 0) 0 with h|h
  · obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:ℝ) ≤ π/2 by positivity)
      hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f (π/2)) from ⟨h,by linarith⟩)
    exact ⟨t,ht⟩
  · obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ π/2 by positivity)
      hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f (π/2)) (f 0) from ⟨by linarith,h⟩)
    exact ⟨t,ht⟩

theorem secondAngleP (a b : ℂ) (h : (b * conj a).re = 0) :
    ∃ t : ℝ, b * Real.cos t = a * (Real.sin t * Complex.I) := by
  by_cases ha : a = 0
  · exact ⟨π/2, by simp [ha]⟩
  let k := (b/a).im
  have hz : (b/a).re = 0 := by
    rw [Complex.div_re, ← add_div, show b.re * a.re + b.im * a.im = 0 by simpa [Complex.mul_re] using h]
    simp
  have eq : b = ((k : ℂ) * I) * a := by
    apply (div_eq_iff ha).mp
    apply Complex.ext <;> simp [k,hz]
  let t := Real.arctan k
  have hc : Real.cos t ≠ 0 := (Real.cos_arctan_pos k).ne'
  have hs : (Real.sin t : ℂ) = k * (Real.cos t : ℂ) := by
    have g : Real.tan t = k := Real.tan_arctan k
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hc] at g
    exact_mod_cast g
  exact ⟨t, by rw [hs,eq]; ring⟩

theorem upperP (U : SmallP) (h : uniP U) (g : U 0 1 = 0) : offP U := by
  have u := h.other
  have e (i j : Fin 2) := congrArg (fun A : SmallP => A i j) u
  have ha : U 0 0 ≠ 0 := by
    intro z
    simpa [Matrix.mul_apply, Fin.sum_univ_two,g,z] using e 0 0
  have f : U 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two,g,ha] using e 1 0
  intro i j ne
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact g
  · exact f
  · exact (ne rfl).elim

theorem eulerP (U : SmallP) (h : uniP U) :
    ∃ (D : SmallP) (x y : ℝ), uniP D ∧ offP D ∧ U = D * (turnP 0 x * turnP 1 y) := by
  obtain ⟨t,ht⟩ := firstAngleP (U 0 0) (U 0 1)
  let V := U * turnP 1 t
  have h0 : V 0 0 = U 0 0 * Real.cos t + U 0 1 * Real.sin t := by
    simp [V, Matrix.mul_apply, Fin.sum_univ_two,turnP,rot_entryP,axisP,bitSignP,unitP]
  have h1 : V 0 1 = U 0 1 * Real.cos t - U 0 0 * Real.sin t := by
    simp [V, Matrix.mul_apply, Fin.sum_univ_two,turnP,rot_entryP,axisP,bitSignP,unitP]
    ring
  rw [← h1,← h0] at ht
  obtain ⟨r,hr⟩ := secondAngleP _ _ ht
  have hD := (h.mul (turn_uniP 1 t)).mul (turn_uniP 0 r)
  refine ⟨V * turnP 0 r, -r, -t, hD,upperP _ hD ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [turnP,rot_entryP,axisP, of_apply]
    norm_num [unitP,bitSignP,-Complex.ofReal_cos,-Complex.ofReal_sin]
    linear_combination hr
  · rw [← turn_adjP, ← turn_adjP, ← mul_assoc, mul_assoc V, (turn_uniP _ _).other, mul_one]
    unfold V
    rw [mul_assoc, (turn_uniP _ _).other, mul_one]

/- For a nonzero flip a, simultaneously implement the two Euler rotations on every pair. Each layer has determinant one. -/
open Matrix
open scoped Pointwise
variable {K : Type} [Fintype K] [DecidableEq K]

theorem bitP (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide

theorem pairsP (a : BP n) (ha : a ≠ 0) :
    ∃ (K : Type) (_ : Fintype K) (e : Fin 2 × K ≃ BP n),
      ∀ i q, e (i+1,q) = e (i,q)+a := by
  classical
  let V := plusP ⊥ a
  obtain ⟨r,t,hr,ht⟩ := repP V
  let f : Fin 2 → V := fun i => if i=0 then 0 else ⟨a,plus_inP _ _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have g := congrArg Subtype.val h
      rcases bitP i with rfl|rfl <;> rcases bitP j with rfl|rfl <;>
        simp [f,ha, Ne.symm ha] at g ⊢
    · rintro ⟨x,hx⟩
      simp only [V, plus_iffP, AddSubgroup.mem_bot,add_eq_zero_iff_eq_neg,minusP] at hx
      rcases hx with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  let k := Equiv.ofBijective f hf
  refine ⟨BP n ⧸ V, inferInstance, (Equiv.prodCongr k (Equiv.refl _)).trans r, ?_⟩
  intro i q
  change r (k (i+1),q) = r (k i,q) + a
  rw [hr,hr,add_right_comm _ (t q)]
  have g : (k (i+1)).val = (k i).val + a := by
    rcases bitP i with rfl|rfl
    · exact (zero_add a).symm
    · exact (twiceP a).symm
  rw [g]

noncomputable def goodP (n : ℕ) : GateP n := fun l => {U | U ∈ gatesP n l ∧ U.det = 1}
noncomputable def layerP (e : Fin 2 × K ≃ BP n) (s : Fin 2) (θ : K → ℝ) :=
  packP e e (fun q => turnP s (θ q))

theorem layer_detP (e : Fin 2 × K ≃ BP n) (s : Fin 2) (θ : K → ℝ) :
    (layerP e s θ).det = 1 := by
  simp only [layerP, packP, det_submatrix_equiv_self, det_blockDiagonal, turn_detP,
    Finset.prod_const_one]

omit [Fintype K] in
theorem layer_zeroP (e : Fin 2 × K ≃ BP n) (s : Fin 2) :
    layerP e s 0 = 1 := by
  simp only [layerP,Pi.zero_apply,turn_zeroP,packP]
  exact (congrArg (fun T : SqP (Fin 2 × K) => T.submatrix e.symm e.symm)
    (blockDiagonal_one (o := K) (m := Fin 2) (α := ℂ))).trans (submatrix_one_equiv _)
theorem layer_addP (e : Fin 2 × K ≃ BP n) (s : Fin 2) (x y : K → ℝ) :
    layerP e s (x+y) = layerP e s x * layerP e s y := by
  simp only [layerP,pack_mulP,Pi.add_apply,turn_addP]

omit [Fintype K] [DecidableEq K] in
theorem pair_chiP (e : Fin 2 × K ≃ BP n) (a b : BP n)
    (he : ∀ i q, e (i+1,q) = e (i,q)+a) (j q) :
    chiP (e (j,q)) b = chiP (e (0,q)) b * bitSignP (j * dotP a b) := by
  rcases bitP j with rfl|rfl
  · simp [bitSignP]
  have g : e (1,q) = e (0,q) + a := he 0 q
  rw [g,chi_symP,chi_addP,chi_symP b a,chi_symP b (e (0,q)),one_mul]; rfl

omit [Fintype K] [DecidableEq K] in
theorem pair_wordP (e : Fin 2 × K ≃ BP n) (a b : BP n)
    (he : ∀ i q, e (i+1,q) = e (i,q)+a) (u : ℂ) (g : phaseP a b = u * unitP (dotP a b))
    (i j : Fin 2) (q : K) :
    wordP (a,b) (e (i,q)) (e (j,q)) =
      u * (chiP (e (0,q)) b : ℂ) * axisP (dotP a b) i j := by
  classical
  rw [word_eqP,← he, pair_chiP e a b he j q, g]
  have h : e (i,q) = e (j+1,q) ↔ i ≠ j := by
    simp only [e.injective.eq_iff,Prod.mk.injEq, and_true]
    exact (show ∀ i j : Fin 2, i=j+1 ↔ i≠j by decide) i j
  by_cases hij : i=j <;> simp [h,hij,axisP]
  ring

theorem layer_gateP (e : Fin 2 × K ≃ BP n) (a b : BP n)
    (he : ∀ i q, e (i+1,q) = e (i,q)+a) (t : ℝ) :
    layerP e (dotP a b) (fun q => t * chiP (e (0,q)) b) ∈ goodP n (a,b) := by
  refine ⟨?_,layer_detP _ _ _⟩
  have hx : ∃ v : ℝ, (Real.cos v : ℂ) = Real.cos t ∧
      ∃ u : ℂ, phaseP a b = u * unitP (dotP a b) ∧ (Real.sin v : ℂ) * u = Real.sin t := by
    rcases phase_signP a b with h|h
    · exact ⟨t,rfl,1, by rw [one_mul,h],mul_one _⟩
    · exact ⟨-t, by rw [Real.cos_neg],-1, by rw [neg_one_mul,h],by simp⟩
  obtain ⟨v,hc,u,hu,hs⟩ := hx
  refine ⟨v,?_⟩
  ext x y
  obtain ⟨⟨i,q⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,r⟩,rfl⟩ := e.surjective y
  rw [layerP,pack_entryP,rot_entryP,hc]
  by_cases h : q = r
  · subst r
    rw [pair_wordP e a b he u hu, ite_eq_left rfl, turnP,rot_entryP]
    simp only [e.injective.eq_iff,Prod.mk.injEq,and_true, chiP,signed_cosP,signed_sinP,
      Complex.ofReal_mul]
    rw [← hs]
    ring
  · have g : e (i,q) ≠ e (j+1,r) := fun z => h (congrArg Prod.snd (e.injective z))
    have g' : e (i,q) ≠ e (j,r) := fun z => h (congrArg Prod.snd (e.injective z))
    rw [word_eqP,← he, ite_eq_right g, ite_eq_right g', ite_eq_right h]
    ring

noncomputable def listP (a : BP n) (S : BP n → Prop) [DecidablePred S] :=
  (Finset.univ.filter S).toList.map fun b => (a,b)
theorem list_exactP (a : BP n) (S : BP n → Prop) [DecidablePred S] :
    exactP (fun p : LabP n => p.1 = a ∧ S p.2) (listP a S) := by
  constructor
  · exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) (Finset.nodup_toList _)
  · rintro ⟨x,y⟩
    simp [listP, and_comm, eq_comm]

theorem layer_useP (e : Fin 2 × K ≃ BP n) (a : BP n)
    (he : ∀ i q, e (i+1,q) = e (i,q)+a) (s : Fin 2) (θ : K → ℝ) :
    layerP e s θ ∈ useP (goodP n) (listP a (fun b => dotP a b=s)) := by
  let f : BP n → ℝ := fun x => θ (e.symm x).2 * bitSignP ((e.symm x).1 * s)
  have hf (x) : f (x+a) = bitSignP s * f x := by
    obtain ⟨⟨i,q⟩,rfl⟩ := e.surjective x
    simp only [f, ← he,e.symm_apply_apply,add_mul,one_mul,sign_mulP]
    ring
  let l := (Finset.univ.filter (fun b => dotP a b=s)).toList
  let g := fun b q => walshP f b * chiP (e (0,q)) b
  have gg (b) (h : b ∈ l) : layerP e s (g b) ∈ goodP n (a,b) := by
    have h' : dotP a b = s := (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
    subst s
    exact layer_gateP e a b he _
  have eq : (fun q => ∑ b ∈ l.toFinset, g b q) = θ := by
    funext q
    simp only [l,g,Finset.toList_toFinset,selectP f a s hf]
    simp [f,bitSignP]
  have h := listUseP (goodP n) a (layerP e s) (layer_zeroP e s) (layer_addP e s)
    l (Finset.nodup_toList _) g gg
  rw [eq] at h
  exact h

theorem pair_seedP (a : BP n) (ha : a ≠ 0) :
    routeP (goodP n) ⊥ (plusP ⊥ a) (fun x => x = a) := by
  classical
  obtain ⟨K,hK,e,he⟩ := pairsP a ha
  let r (s : Fin 2) := listP a (fun b => dotP a b=s)
  refine ⟨r 0 ++ r 1, exact_joinP (list_exactP _ _) (list_exactP _ _) ?_ ?_, ?_⟩
  · intro x h g
    exact zero_ne_one (h.2.symm.trans g.2)
  · intro x
    have f := bitP (dotP a x.2)
    exact ⟨fun h => f.imp (fun g => ⟨h,g⟩) (fun g => ⟨h,g⟩), fun h => h.elim And.left And.left⟩
  intro U hu
  have z (i j : Fin 2) (q r : K) (ne : q ≠ r) : U (e (i,q)) (e (j,r)) = 0 := by
    by_contra h
    have g : e (i,q)+e (j,r) ∈ plusP ⊥ a := hu.2 _ _ h
    simp only [plus_iffP,AddSubgroup.mem_bot,add_eq_zero_iff_eq_neg,minusP] at g
    rcases g with g|g
    · exact ne (congrArg Prod.snd (e.injective g))
    · have w : e (i,q) = e (j+1,r) := by
        rw [he, ← g, ← add_assoc, add_comm (e (j,r)) (e (i,q)),dropP]
      exact ne (congrArg Prod.snd (e.injective w))
  obtain ⟨F,rfl⟩ := pack_outP e e U z
  choose D x y ud hd eq using fun q => eulerP _ ((pack_uniP e e F).mp hu.1 q)
  refine ⟨packP e e D, layerP e 0 x * layerP e 1 y, ⟨(pack_uniP _ _ _).mpr ud,?_⟩,?_,?_⟩
  · apply pack_hasP
    intro i j q h
    have g : i=j := by by_contra ne; exact h (hd q _ _ ne)
    subst j
    exact AddSubgroup.mem_bot.mpr (twiceP _)
  · rw [use_appendP]
    exact Set.mul_mem_mul (layer_useP e a he _ _) (layer_useP e a he _ _)
  · unfold layerP
    rw [pack_mulP,pack_mulP,← funext eq]

/- Adjust one real lift by the total phase. The adjusted lifts have zero sum, so no all-identity label is needed. -/
open Matrix
open scoped Pointwise

noncomputable def phP (t : ℝ) := Complex.exp (-(t:ℂ)*Complex.I)
noncomputable def diagP (f : BP n → ℝ) : SqP (BP n) := diagonal (fun x => phP (f x))

theorem ph_addP (x y : ℝ) : phP (x+y) = phP x * phP y := by
  unfold phP
  rw [← Complex.exp_add, Complex.ofReal_add,neg_add,add_mul]
theorem ph_subP (x y : ℝ) : phP (x-y) = phP x / phP y := by
  unfold phP
  rw [← Complex.exp_sub,Complex.ofReal_sub,neg_sub,sub_mul]
  congr 1
  ring
theorem ph_prodP (f : BP n → ℝ) :
    (∏ x, phP (f x)) = phP (∑ x, f x) := by
  simp only [phP,← Complex.exp_sum,← Finset.sum_mul,Finset.sum_neg_distrib,Complex.ofReal_sum]
theorem diag_zeroP : diagP (0 : BP n → ℝ) = 1 := by
  simp [diagP,phP]
theorem diag_addP (f g : BP n → ℝ) : diagP (f+g) = diagP f * diagP g := by
  simp [diagP,ph_addP,diagonal_mul_diagonal]

theorem diag_gateP (b : BP n) (t : ℝ) :
    diagP (fun x => t * chiP x b) = rotP (wordP (0,b)) t := by
  have hp : phaseP 0 b = 1 := by simp [phaseP,unitP]
  ext i j
  rw [rot_entryP,word_eqP,add_zero,hp]
  unfold diagP
  by_cases g : i=j
  · subst j
    rw [diagonal_apply_eq, phP, Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg,Real.sin_neg]
    simp only [chiP,signed_cosP,signed_sinP,Complex.ofReal_neg,Complex.ofReal_mul,ite_true]
    ring
  · simp [g]

theorem diag_logP (U : SqP (BP n)) (h : bandP ⊥ U) (hd : U.det = 1) :
    ∃ f, diagP f = U ∧ (∑ x, f x) = 0 := by
  let u (x) := U x x
  have e : U = diagonal u := by
    ext i j
    by_cases g : i=j
    · subst j; rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ g]
    by_contra ne
    have z := h.2 i j ne
    exact g (by simpa only [onP,AddSubgroup.mem_bot,add_eq_zero_iff_eq_neg,minusP] using z)
  have un (x) : ‖u x‖ = 1 := by
    have h' := h.1.other
    rw [e,diagonal_conjTranspose,diagonal_mul_diagonal] at h'
    have hx := congrArg (fun T : SqP (BP n) => T x x) h'
    simp only [diagonal_apply_eq,one_apply_eq,Pi.star_apply] at hx
    have eq := congrArg norm hx
    rw [norm_mul,norm_star,norm_one] at eq
    nlinarith [norm_nonneg (u x)]
  let g := fun x => -Complex.arg (u x)
  have hg (x) : phP (g x) = u x := by
    simpa [phP,g,un x] using Complex.norm_mul_exp_arg_mul_I (u x)
  have he : phP (∑ x, g x) = 1 := by
    rw [← ph_prodP]
    simp only [hg]
    rwa [e,det_diagonal] at hd
  refine ⟨fun x => g x - (if x=0 then ∑ y, g y else 0),?_,?_⟩
  · rw [e]
    unfold diagP
    congr 1
    funext x
    rw [ph_subP,hg]
    split_ifs <;> simp [he,show phP 0 = 1 by simp [phP]]
  · simp [Finset.sum_sub_distrib]

theorem diag_useP (U : SqP (BP n)) (h : bandP ⊥ U) (hd : U.det = 1) :
    U ∈ useP (gatesP n) (listP 0 (fun b => b ≠ 0)) := by
  obtain ⟨f,rfl,hf⟩ := diag_logP U h hd
  let l := (Finset.univ.filter (fun b : BP n => b ≠ 0)).toList
  let g := fun b x => walshP f b * chiP x b
  have g0 : walshP f 0 = 0 := by simp [walshP,chi_zeroP,hf]
  have eq : (fun x => ∑ b ∈ l.toFinset, g b x) = f := by
    funext x
    simp only [l,g,Finset.toList_toFinset]
    refine Eq.trans ?_ (invertP f x)
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hn
    have e : b = 0 := by simpa using hn
    rw [e,g0,zero_mul]
  have t := listUseP (gatesP n) 0 diagP diag_zeroP diag_addP l (Finset.nodup_toList _) g
    (fun b _ => ⟨walshP f b,(diag_gateP b _).symm⟩)
  rw [eq] at t
  exact t

theorem good_resultP (l : List (LabP n)) (T : SqP (BP n)) (h : T ∈ useP (goodP n) l) :
    T ∈ useP (gatesP n) l ∧ T.det = 1 := by
  induction l generalizing T with
  | nil =>
    have ht : T = 1 := Set.mem_one.mp h
    simp [ht,useP]
  | cons b l ih =>
    obtain ⟨A,ha,B,hb,rfl⟩ := Set.mem_mul.mp
      (show T ∈ goodP n b * useP (goodP n) l from h)
    obtain ⟨t,d⟩ := ih B hb
    exact ⟨Set.mul_mem_mul ha.1 t,by rw [det_mul,ha.2,d,one_mul]⟩

theorem universalP (n : ℕ) :
    ∃ l, exactP (fun p : LabP n => p ≠ 0) l ∧
      ∀ U : SqP (BP n), uniP U → U.det = 1 → U ∈ useP (gatesP n) l := by
  obtain ⟨l,hl,h⟩ := fullRouteP (goodP n) pair_seedP ⊤
  refine ⟨listP 0 (fun b => b ≠ 0) ++ l, exact_joinP (list_exactP _ _) hl ?_ ?_, ?_⟩
  · intro x h g; exact g.2 h.1
  · rintro ⟨a,b⟩
    simp only [ne_eq,Prod.mk_eq_zero,AddSubgroup.mem_top,true_and]
    tauto
  intro U hu hd
  obtain ⟨D,T,hD,hT,rfl⟩ := h U ⟨hu,fun _ _ _ => AddSubgroup.mem_top _⟩
  obtain ⟨g,t⟩ := good_resultP l T hT
  rw [det_mul,t,mul_one] at hd
  rw [use_appendP]
  exact Set.mul_mem_mul (diag_useP D hD hd) g

/- Turn the fixed list into the required equivalence, then recover the angles in exactly that list order. -/
open Matrix
open scoped Pointwise
abbrev LabelsP (n : ℕ) := {p : Fin n → Fin 4 // p ≠ (fun _ => (0 : Fin 4))}

theorem lengthP (n : ℕ) : Fintype.card (LabelsP n) = 4^n-1 := by
  simp [LabelsP, Fintype.card_subtype_compl]

theorem orderP {l : List (LabP n)} (h : exactP (fun p => p ≠ 0) l) :
    ∃ e : Fin l.length ≃ LabelsP n, ∀ i, (e i).val = rawP (l.get i) := by
  have hn (i : Fin l.length) : l.get i ≠ 0 := (h.2 _).mp (List.get_mem _ _)
  have h0 : rawP (0 : LabP n) = (fun _ => 0) := rfl
  let f := fun i => (⟨rawP (l.get i),fun he => hn i (raw_injP (he.trans h0.symm))⟩ : LabelsP n)
  have hf : Function.Injective f := by
    intro i j e
    exact h.1.get_inj_iff.mp (raw_injP (congrArg Subtype.val e))
  have hg : Function.Surjective f := by
    intro x
    obtain ⟨p,hp⟩ := raw_surP x.val
    have hm : p ∈ l := (h.2 p).mpr (by intro g; apply x.property; rw [← hp,g,h0])
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    exact ⟨i,Subtype.ext ((congrArg rawP hi).trans hp)⟩
  exact ⟨Equiv.ofBijective f ⟨hf,hg⟩,fun i => rfl⟩

theorem anglesP (l : List (LabP n)) (U : SqP (BP n)) (h : U ∈ useP (gatesP n) l) :
    ∃ θ : Fin l.length → ℝ,
      U = (List.ofFn (fun i => rotP (wordP (l.get i)) (θ i))).prod := by
  induction l generalizing U with
  | nil =>
    exact ⟨fun _ => 0, by simpa using (Set.mem_one.mp h : U = 1)⟩
  | cons b l ih =>
    obtain ⟨_,⟨a,rfl⟩,B,hb,rfl⟩ := Set.mem_mul.mp
      (show U ∈ gatesP n b * useP (gatesP n) l from h)
    obtain ⟨θ,rfl⟩ := ih B hb
    refine ⟨Fin.cons a θ,?_⟩
    simp [List.ofFn_succ]

theorem expressP (m : ℕ) (l : List (LabP n)) (eq : l.length = m)
    (e : Fin l.length ≃ LabelsP n) (he : ∀ i, (e i).val = rawP (l.get i))
    (hu : ∀ U, uniP U → U.det = 1 → U ∈ useP (gatesP n) l) :
    ∃ order : Fin m ≃ LabelsP n, ∀ U : SqP (BP n), Uᴴ * U = 1 → U.det = 1 →
      ∃ angles : Fin m → ℝ, U = (List.ofFn fun j => rotP
        (Matrix.of fun x y : BP n => ∏ k, cellP ((order j).val k) (x k) (y k)) (angles j)).prod := by
  subst m
  refine ⟨e, fun U h d => ?_⟩
  obtain ⟨θ,hθ⟩ := anglesP _ _ (hu U h d)
  exact ⟨θ, by simp only [he]; exact hθ⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  obtain ⟨l,h,g⟩ := universalP n
  obtain ⟨e,he⟩ := orderP h
  have eq : l.length = 4^n-1 := by
    simpa only [Fintype.card_fin,lengthP] using Fintype.card_congr e
  exact expressP _ l eq e he g
