# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Universal unitary synthesis using each nonidentity Pauli word once

## Original statement

    For every positive integer $n$, is there an ordering $(P_1,\ldots,P_d)$ of $\mathcal P_n$ such that every $U\in\mathrm{SU}(2^n)$ can be written as
    $$U=e^{-\mathrm{i}\theta_1P_1}\,e^{-\mathrm{i}\theta_2P_2}\cdots e^{-\mathrm{i}\theta_dP_d}$$
    for some independent real angles $(\theta_1,\ldots,\theta_d)\in\mathbb R^d$? The ordering is fixed for the given $n$, and the angles may depend on $U$.

## Source or original work

    David Wierichs, Korbinian Kottmann and Nathan Killoran, Unitary synthesis with optimal brick wall circuits, arXiv preprint, first version, 2025. Appendix C, subsection one, Lie algebra product ansatz, page thirteen, equation C two and figure eleven.

## Definitions and assumptions

    Use the standard Pauli matrices
    $$I_2=\begin{pmatrix}1&0\\0&1\end{pmatrix},\qquad X=\begin{pmatrix}0&1\\1&0\end{pmatrix},$$
    $$Y=\begin{pmatrix}0&-\mathrm{i}\\\mathrm{i}&0\end{pmatrix},\qquad Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.$$
    Let $\mathcal P_n$ consist of the tensor products $A_1\otimes\cdots\otimes A_n$ with $A_j\in\{I_2,X,Y,Z\}$, excluding $I_2^{\otimes n}$. Thus $d=4^n-1$. Here $\mathrm{SU}(2^n)$ consists of complex matrices $U$ of size $2^n$ with $U^\dagger U=I_{2^n}$ and $\det U=1$, where $U^\dagger$ denotes conjugate transpose.
