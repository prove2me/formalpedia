-- Prove2me | Theorems.hex_c5.hex_c6.Thm_FermiLindbladLearn_theorem_4_5
-- name    : FermiLindbladLearn.theorem_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:41:45.009627+00:00
-- url     : https://prove2.me/theorems/c5c67460-6661-5ccb-841d-f6411e15501d
-- title:
--   Theorem 4.5 — restricted-data diagonal-extension identity $\chi^{[R]}_{A,B}=\sum_{E\subseteq\mathcal M(R^c)}s_R(A,B;E)\chi_{A\sqcup E,B\sqcup E}$
-- statement:
--   Let $\mathcal L$ be a parity-covariant map on $m$ modes with coefficients $\chi$ (16) and dressed entries $\Lambda$ (25), and let $R\subseteq[m]$ be any mode set. (i) For every $A,B\subseteq\mathcal M(R)$ with $\pi(A)=\pi(B)$,
--   $$\chi^{[R]}_{A,B}=\sum_{E\subseteq\mathcal M(R^c)}s_R(A,B;E)\,\chi_{A\sqcup E,B\sqcup E}\qquad(34),$$
--   where $\chi^{[R]}$ is the restricted dressed coefficient array (30), built from $\Lambda_{C,D}$ ($C,D\subseteq\mathcal M(R)$) with the trace $\mathrm{tr}_R$ of the abstract $|R|$-mode CAR algebra (Majoranas ordered as the subsequence of $\gamma_1<\dots<\gamma_{2m}$). (ii) Under $k$-locality ($\mathcal L\in\mathbb L_k$), every summand with $|\mathrm{supp}_f(A,B)\cup\mathrm{supp}_f(E)|>k$ vanishes.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: $\mathrm{tr}_R$, the trace of the abstract $|R|$-mode CAR algebra → the trace of the $|R|$-mode Jordan–Wigner matrices of the relabelled label sets (`relabel R`, order-preserving on the modes of $R$); reason: a concrete $2^{|R|}$-dimensional CAR representation with the inherited Majorana order; traces of monomial products do not depend on the representation
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Theorem 4.5, p. 11

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Theorem 4.5 (Restricted-data diagonal-extension identity), arXiv:2610.00448v1, p. 11. Let `L`
be a parity-covariant map with coefficients `χ` (16) and dressed entries `Λ` (25), and let
`R ⊆ [m]` (any `R`). (i) For every `A, B ⊆ ℳ(R)` with `π(A) = π(B)`,
`χ^{[R]}_{A,B} = Σ_{E ⊆ ℳ(Rᶜ)} s_R(A,B;E) χ_{A⊔E, B⊔E}` (34), with `χ^{[R]}` the restricted
dressed coefficient array (30) computed with the trace of the abstract `|R|`-mode CAR algebra.
(ii) Under `k`-locality (`L ∈ L_k`), only terms with `|supp_f(A,B) ∪ supp_f(E)| ≤ k` can be
nonzero. -/
theorem theorem_4_5 {m : ℕ} (hm : 1 ≤ m) (L : SOp m) (hL : IsParityCov L) (R : Finset (Fin m)) :
    (∀ A B : Lab m, A ⊆ Mset R → B ⊆ Mset R → par A = par B →
      chiR (Lam L) R A B = ∑ E ∈ (Mset Rᶜ).powerset, sR A B E * chi L (A ∪ E) (B ∪ E)) ∧
    ∀ k : ℕ, InLk k L → ∀ A B : Lab m, A ⊆ Mset R → B ⊆ Mset R → par A = par B →
      ∀ E ⊆ Mset Rᶜ, k < (suppF2 A B ∪ suppF E).card →
        sR A B E * chi L (A ∪ E) (B ∪ E) = 0 := by sorry

end FermiLindbladLearn
