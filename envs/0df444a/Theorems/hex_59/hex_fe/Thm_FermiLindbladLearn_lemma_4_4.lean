-- Prove2me | Theorems.hex_59.hex_fe.Thm_FermiLindbladLearn_lemma_4_4
-- name    : FermiLindbladLearn.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:25.521949+00:00
-- url     : https://prove2.me/theorems/59fed169-8644-57a2-9cc2-e14deb4ad1b0
-- title:
--   Lemma 4.4 — signed dressed inversion (29)
-- statement:
--   For a parity-covariant map $\mathcal L$ on $m$ modes and every $A,B\subseteq[2m]$,
--   $$\chi_{A,B}=d^{-3}\sum_{C,D\subseteq[2m]}(-1)^{\pi(D)\pi(B)}\Lambda_{C,D}\,\mathrm{tr}[\Gamma_C\Gamma_B\Gamma_D\Gamma_A],$$
--   including the case $\pi(A)\ne\pi(B)$, where both sides vanish.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: the parity-covariance assumption of Section 4 (stated in Lemma 4.3) → hypothesis `IsParityCov L`; reason: the standing assumption of the subsection, made explicit
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma 4.4, p. 10

import Mathlib
import Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Lemma 4.4 (Signed dressed inversion), arXiv:2610.00448v1, p. 10. For a parity-covariant map
(the standing assumption of Section 4) and every `A, B ⊆ [2m]`,
`χ_{A,B} = d^{−3} Σ_{C,D ⊆ [2m]} (−1)^{π(D)π(B)} Λ_{C,D} tr[Γ_C Γ_B Γ_D Γ_A]` (29). -/
theorem lemma_4_4 {m : ℕ} (hm : 1 ≤ m) (L : SOp m) (hL : IsParityCov L) (A B : Lab m) :
    chi L A B = (((2 : ℂ) ^ m) ^ 3)⁻¹ *
      ∑ C : Lab m, ∑ D : Lab m,
        (-1 : ℂ) ^ (par D * par B) * Lam L C D * (Gam m C * Gam m B * Gam m D * Gam m A).trace := by sorry

end FermiLindbladLearn
