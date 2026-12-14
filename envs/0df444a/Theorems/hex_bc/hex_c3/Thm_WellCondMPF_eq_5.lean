-- Prove2me | Theorems.hex_bc.hex_c3.Thm_WellCondMPF_eq_5
-- name    : WellCondMPF.eq_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:48.027046+00:00
-- url     : https://prove2.me/theorems/bcc34415-fd4d-5915-96fd-d77ffffb8963
-- title:
--   Eq. (5) (the square Vandermonde system (4) is solved by $a_j=\prod_{q\ne j}k_j^2/(k_j^2-k_q^2)$)
-- statement:
--   In the square case $M=m$, for pairwise distinct positive reals $k_1,\dots,k_m$, the coefficients
--
--   $$a_j=\prod_{q\ne j}\frac{k_j^2}{k_j^2-k_q^2}=\prod_{q\ne j}\frac{1}{1-(k_q/k_j)^2}$$
--
--   solve system (4): $\sum_ja_j=1$ and $\sum_ja_jk_j^{-2l}=0$ for $1\le l\le m-1$.
--
--   Differences from the source:
--   - generalization: the exponents k_j of system (4) (positive integers in Eq. (3)) → any pairwise distinct positive reals k_1, …, k_m; reason: the paper applies Eq. (5) to the real exponents k″_j and k′_j on p. 3; distinct positive integers are an instance
--   - encoding: no explicit distinctness condition → Function.Injective k; reason: a nondegeneracy condition that only excludes undefined cases: for k_j = k_q the denominators k_j² − k_q² vanish
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, Eq. (5), p. 2

import Mathlib
import Definitions.hex_18.hex_00.Def_WellCondMPF_Multiproduct

set_option autoImplicit false

namespace WellCondMPF

/-- **Eq. (5)** (arXiv:1907.11679v2, Eq. (5), p. 2). In the square case `M = m`, for pairwise
distinct positive reals `k_1, …, k_m`, the coefficients
`a_j = Π_{q ≠ j} k_j² / (k_j² − k_q²) = Π_{q ≠ j} 1 / (1 − (k_q/k_j)²)` solve system (4). -/
theorem eq_5 (m : ℕ) (k : Fin m → ℝ) (hpos : ∀ j, 0 < k j) (hinj : Function.Injective k) :
    SolvesSystem4 m k (eq5Coef k) ∧
      ∀ j : Fin m, eq5Coef k j = ∏ q ∈ Finset.univ.erase j, 1 / (1 - (k q / k j) ^ 2) := by sorry

end WellCondMPF
