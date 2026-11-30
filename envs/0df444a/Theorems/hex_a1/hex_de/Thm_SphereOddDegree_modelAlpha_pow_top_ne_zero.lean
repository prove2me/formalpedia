-- Prove2me | Theorems.hex_a1.hex_de.Thm_SphereOddDegree_modelAlpha_pow_top_ne_zero
-- name    : SphereOddDegree.modelAlpha_pow_top_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:29.576795+00:00
-- url     : https://prove2.me/theorems/a1dec55a-1838-4b04-97cb-c3363298ce6a
-- title:
--   Sphere Odd Degree: model Alpha pow top ne zero
-- statement:
--   **The top power is nonzero.** `αⁿ ≠ 0` in the model ring — the model-side
--   form of "`αⁿ ≠ 0`", i.e. the top class survives.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingModel.lean#L105-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingModel.lean#L105-L107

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

theorem SphereOddDegree.modelAlpha_pow_top_ne_zero (n : ℕ) :
    (modelAlpha n) ^ n ≠ 0 := by sorry
