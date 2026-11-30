-- Prove2me | Theorems.hex_57.hex_bf.Thm_SubspaceTheorem_weight_sum_product_bound
-- name    : SubspaceTheorem.weight_sum_product_bound
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-27T10:13:42.803301+00:00
-- url     : https://prove2.me/theorems/57bf1ef1-cf09-5bd5-941b-e7cf182c44fa
-- title:
--   Product of Powers Bounded by Weight-Sum Exponent
-- statement:
--   Let $H > 1$ be a real number, let $m \ge 0$ be a natural number, let $e_1, \dots, e_m \in \mathbb{R}$ be real exponents satisfying $\sum_{i=1}^m e_i \le -\eta$ for some $\eta > 0$. Then
--
--   $$
--   \prod_{i=1}^m H^{e_i} = H^{\,\sum_{i=1}^m e_i} \;\le\; H^{-\eta}.
--   $$
--
--   In particular, since $H > 1$ and $-\eta < 0$, the product is strictly less than $1$. This estimate is the key height bound in the Subspace Theorem: once the exponents of each archimedean and $p$-adic linear form are fixed to satisfy the global sum condition $\sum_i e_{i,\infty} + \sum_{p \in S}\sum_i e_{i,p} \le -\eta$, the product of all $H^{e_{i,\cdot}}$ is at most $H^{-\eta}$, confirming that solutions are genuinely small relative to their height.
--
--   **Formalization Note** The product uses `∏ i : Fin m` over `H ^ e i` with real-number powers (`Real.rpow`). The conclusion follows from the identity $\prod_i H^{e_i} = H^{\sum_i e_i}$ (via `Real.rpow_natCast` and log-linearity of `rpow`) together with monotonicity of $H^{\cdot}$ for $H > 1$.
-- source:
--   W. M. Schmidt, Diophantine Approximation, Springer 1980, Chapter VI §3; E. Bombieri and W. Gubler, Heights in Diophantine Geometry, Cambridge 2006, Chapter 7.

import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace SubspaceTheorem

theorem weight_sum_product_bound
    (m : ℕ) (H : ℝ) (hH : 1 < H)
    (e : Fin m → ℝ) (η : ℝ) (hη : 0 < η)
    (hsum : ∑ i : Fin m, e i ≤ -η) :
    ∏ i : Fin m, H ^ e i ≤ H ^ (-η) := by sorry

end SubspaceTheorem
