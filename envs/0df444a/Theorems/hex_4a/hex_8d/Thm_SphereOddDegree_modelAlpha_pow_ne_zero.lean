-- Prove2me | Theorems.hex_4a.hex_8d.Thm_SphereOddDegree_modelAlpha_pow_ne_zero
-- name    : SphereOddDegree.modelAlpha_pow_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:03:47.794738+00:00
-- url     : https://prove2.me/theorems/4a8d6fc7-d4e1-4b95-9fb5-b0444561a1f5
-- title:
--   Sphere Odd Degree: model Alpha pow ne zero
-- statement:
--   **Sub-truncation nonvanishing.** `αᵏ ≠ 0` for every `k ≤ n`: every power
--   strictly below the truncation bound is nonzero in the model ring.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingModel.lean#L98-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingModel.lean#L98-L101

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

theorem SphereOddDegree.modelAlpha_pow_ne_zero (n k : ℕ) (hk : k ≤ n) :
    (modelAlpha n) ^ k ≠ 0 := by sorry
