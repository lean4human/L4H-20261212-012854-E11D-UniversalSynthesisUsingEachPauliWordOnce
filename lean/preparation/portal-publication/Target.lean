import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    let BasisState := Fin n → Fin 2
    let Mat := Matrix BasisState BasisState ℂ
    let PauliWord := {p : Fin n → Fin 4 // p ≠ (fun _ => (0 : Fin 4))}
    let singlePauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun p i j =>
        if p = 0 then
          if i = j then 1 else 0
        else if p = 1 then
          if i = j then 0 else 1
        else if p = 2 then
          if i = j then 0 else if i = 0 then -Complex.I else Complex.I
        else
          if i = j then (if i = 0 then 1 else -1) else 0
    let wordMatrix : PauliWord → Mat :=
      fun p i j =>
        Finset.univ.prod (fun k : Fin n => singlePauli (p.val k) (i k) (j k))
    let rotation : PauliWord → ℝ → Mat :=
      fun p angle =>
        (↑(Real.cos angle) : ℂ) • (1 : Mat) -
          (↑(Real.sin angle) : ℂ) • (Complex.I • wordMatrix p)
    ∃ order : Fin (4 ^ n - 1) ≃ PauliWord,
      ∀ U : Mat, Matrix.conjTranspose U * U = 1 → Matrix.det U = 1 →
        ∃ angles : Fin (4 ^ n - 1) → ℝ,
          U = (List.ofFn (fun j : Fin (4 ^ n - 1) => rotation (order j) (angles j))).prod
