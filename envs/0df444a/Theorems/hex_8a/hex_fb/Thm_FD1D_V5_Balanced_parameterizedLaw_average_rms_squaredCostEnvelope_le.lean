-- Prove2me | Theorems.hex_8a.hex_fb.Thm_FD1D_V5_Balanced_parameterizedLaw_average_rms_squaredCostEnvelope_le
-- name    : FD1D.V5.Balanced.parameterizedLaw_average_rms_squaredCostEnvelope_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:47:21.849068+00:00
-- url     : https://prove2.me/theorems/8afbd7bd-2693-5ab2-adcc-39f01045c353
-- title:
--   Balanced: parameterized Law average rms squared Cost Envelope le
-- statement:
--   Balanced-initial-inventory corollary: for every positive horizon, the RMS
--   count-state squared-cost envelope has the stationary constant
--   `2 + sqrt(501/12)`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L378-L440
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L378-L440

import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Balanced
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Balanced.parameterizedLaw_average_rms_squaredCostEnvelope_le
    {m T : ℕ} (hm : 1 ≤ m) (hT : 0 < T) :
    Real.sqrt
        ((∑ t ∈ Finset.range T,
          ((parameterizedKernel m hm).iterate t
            (parameterizedLaw m)).expect
              (parameterizedSquaredCostEnvelope m)) / (T : ℝ)) ≤
      (2 + Real.sqrt (501 / 12)) *
        (parameterA m : ℝ) / (m : ℝ) := by sorry
