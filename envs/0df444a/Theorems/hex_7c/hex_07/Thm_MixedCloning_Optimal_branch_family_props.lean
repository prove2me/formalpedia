-- Prove2me | Theorems.hex_7c.hex_07.Thm_MixedCloning_Optimal_branch_family_props
-- name    : MixedCloning.Optimal.branch_family_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:52:01.200286+00:00
-- url     : https://prove2.me/theorems/7c0728b8-5b26-5de2-af1d-bf0997c57a0f
-- title:
--   Every family of branching isometries is complete, orthogonal and polynomially intertwining
-- statement:
--   Let $\lambda$ have at most $d+1$ rows, and suppose that for each $\lambda'\preceq\lambda$ with at most $d$ rows we are given an isometry $E_{\lambda'}:Q^d_{\lambda'}\to Q^{d+1}_\lambda$ with $E_{\lambda'}\,q_{\lambda'}(V)=q_\lambda(V\oplus 1)\,E_{\lambda'}$ for every unitary $V\in U(d)$. Then:
--
--   1. the intertwining extends to all matrices: $q_\lambda(A\oplus1)\,E_{\lambda'}=E_{\lambda'}\,q_{\lambda'}(A)$ for every $A\in\mathbb C^{d\times d}$;
--   2. the ranges are mutually orthogonal: $E_{\lambda'}^\dagger E_{\lambda''}=0$ for $\lambda'\ne\lambda''$;
--   3. they are complete: $\sum_{\lambda'}E_{\lambda'}E_{\lambda'}^\dagger=I_{Q^{d+1}_\lambda}$.
--
--   These are Eqs. (10)–(12) and $\sum_{\lambda'}\Pi_{\lambda'\subseteq\lambda}=I_\lambda$ of the source, stated for an arbitrary family of embedding maps (the restriction of $Q^{d+1}_\lambda$ to $U(d)$ is multiplicity free).
--
--   **Formalization Note** $Q^d_\lambda$ is `schurModule L d`, the range of the cell-indexed Young operator `youngOperator L d` (row symmetrizer times column antisymmetrizer acting on $(\mathbb C^d)^{\otimes \lambda}$, tensor factors labelled by the cells of $\lambda$); $q_\lambda(A)$ is `q L b A`, the matrix, in an orthonormal basis $b$ of $Q^d_\lambda$, of the restriction of $A^{\otimes\lambda}$ followed by orthogonal projection. $V\oplus1$ is `embedMatrix d V`.
-- source:
--   Grinko–Fanizza–Scharnhorst–Spilecki, Optimal cloning of mixed states (STOC 2027 #243), Section 2.4 (Schur–Weyl duality, Eq. (2)–(5)) and Section 3.4.1; Section 3.4.1, Eqs. (10)–(12), p. 22.

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem branch_family_props (d : ℕ) (L : YoungDiagram) (hL : height L ≤ d+1)
    (E : BranchFamily d L) (hE : IsBranchFamily d L E) :
    (∀ (M : {M : YoungDiagram // M ∈ branches d L}) (A : Op (Fin d)),
      q L (schurBasis L (d+1)) (embedMatrix d A) * E M = E M * q M.val (schurBasis M.val d) A) ∧
    (∀ M N : {M : YoungDiagram // M ∈ branches d L}, M ≠ N → (E M)ᴴ * E N = 0) ∧
    (∑ M, E M * (E M)ᴴ = 1) := by sorry

end MixedCloning.Optimal
