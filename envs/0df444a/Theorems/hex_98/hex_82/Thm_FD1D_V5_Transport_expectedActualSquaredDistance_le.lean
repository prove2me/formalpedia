-- Prove2me | Theorems.hex_98.hex_82.Thm_FD1D_V5_Transport_expectedActualSquaredDistance_le
-- name    : FD1D.V5.Transport.expectedActualSquaredDistance_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:35:48.928156+00:00
-- url     : https://prove2.me/theorems/9882946e-eff9-5e1f-925e-39a34da1f621
-- title:
--   Transport: expected Actual Squared Distance le
-- statement:
--   Minkowski's inequality for the actual selected supply and the recursive
--   quantile, with the deterministic one-cell error made explicit.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/SquaredCost.lean#L91-L195
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/SquaredCost.lean#L91-L195

import Definitions.hex_66.hex_7b.Def_FD1D_V5_QuantileSquared
import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.expectedActualSquaredDistance_le
    (C : SupplyConfiguration L m) (q : DyadicMass L)
    (hq : q.IsProbability) (hsupport : C.Supports q)
    (fallback : Fin m) :
    expectedActualSquaredDistance C q fallback ≤
      (dyadicCellWidth L +
        Real.sqrt
          (∫ u in Icc (0 : ℝ) 1, (q.quantile u - u) ^ 2)) ^ 2 := by sorry
