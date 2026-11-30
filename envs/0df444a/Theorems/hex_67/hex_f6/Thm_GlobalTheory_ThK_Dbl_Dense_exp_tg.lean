-- Prove2me | Theorems.hex_67.hex_f6.Thm_GlobalTheory_ThK_Dbl_Dense_exp_tg
-- name    : GlobalTheory.ThK.Dbl.Dense.exp_tg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:17:26.08452+00:00
-- url     : https://prove2.me/theorems/67f646a2-c6c9-55e6-9424-9609fbbd04e3
-- title:
--   Dense: exp tg
-- statement:
--   The Dense construction uses the exp tg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SchwartzFunctionalEqZeroOfDense.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SchwartzFunctionalEqZeroOfDense.lean#L11-L26

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_EqZeroOfMoments
import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MetaplecticRepresentation
import Definitions.hex_72.hex_df.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchwartzFunctionalEqZeroOfDense
import Theorems.hex_62.hex_85.Thm_PositivityTheory_ThKOwn_eq_zero_PG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open PositivityTheory.ThKOwn (polE eq_zero_PG)

theorem GlobalTheory.ThK.Dbl.Dense.exp_tg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    (hr : r.HasTemperateGrowth) (c : ℂ) (s : ℝ) :
    (fun y => c * Complex.exp ((s : ℂ) * Complex.I * (r y : ℂ))).HasTemperateGrowth := by sorry
