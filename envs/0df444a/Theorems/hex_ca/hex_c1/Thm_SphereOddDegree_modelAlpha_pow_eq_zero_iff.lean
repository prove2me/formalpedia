-- Prove2me | Theorems.hex_ca.hex_c1.Thm_SphereOddDegree_modelAlpha_pow_eq_zero_iff
-- name    : SphereOddDegree.modelAlpha_pow_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:17:48.872195+00:00
-- url     : https://prove2.me/theorems/cac10e77-9d8a-52d2-acce-23e926fbd54f
-- title:
--   Sphere Odd Degree: model Alpha pow eq zero iff
-- statement:
--   **Power-vanishing characterization.** In the model ring `F₂[α]/(αⁿ⁺¹)`, the
--   power `αᵏ` vanishes exactly when `k` reaches the truncation bound, i.e.
--   `αᵏ = 0 ↔ n + 1 ≤ k`. Equivalently, `αᵏ ≠ 0` for all `k ≤ n` and `αᵏ = 0` for all
--   `k ≥ n + 1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingModel.lean#L75-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingModel.lean#L75-L88

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Finrank
import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
set_option autoImplicit true
open Polynomial
open SphereOddDegree

theorem SphereOddDegree.modelAlpha_pow_eq_zero_iff (n k : ℕ) :
    (modelAlpha n) ^ k = 0 ↔ n + 1 ≤ k := by sorry
