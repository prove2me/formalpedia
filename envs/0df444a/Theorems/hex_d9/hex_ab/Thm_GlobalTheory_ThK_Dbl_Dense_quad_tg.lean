-- Prove2me | Theorems.hex_d9.hex_ab.Thm_GlobalTheory_ThK_Dbl_Dense_quad_tg
-- name    : GlobalTheory.ThK.Dbl.Dense.quad_tg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:14:37.619332+00:00
-- url     : https://prove2.me/theorems/d9ab663d-75f2-530b-bdf1-fc2c0e4c1521
-- title:
--   Dense: quad tg
-- statement:
--   The Dense construction uses the quad tg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SchwartzFunctionalEqZeroOfDense.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SchwartzFunctionalEqZeroOfDense.lean#L30-L33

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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.ThK.Dbl.Dense.quad_tg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E ≃L[ℝ] V)
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : (fun x => Q (L x) (L x)).HasTemperateGrowth := by sorry
