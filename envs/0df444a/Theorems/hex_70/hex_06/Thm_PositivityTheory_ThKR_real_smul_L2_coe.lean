-- Prove2me | Theorems.hex_70.hex_06.Thm_PositivityTheory_ThKR_real_smul_L2_coe
-- name    : PositivityTheory.ThKR.real_smul_L2_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:47:25.924578+00:00
-- url     : https://prove2.me/theorems/70060ecc-7dfa-5711-a78e-d0d0ba547415
-- title:
--   Th KR: real smul L2 coe
-- statement:
--   The Th KR construction uses the real smul L2 coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L94-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L94-L94

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix Filter Topology Asymptotics
open scoped Real RealInnerProductSpace ContDiff
open PositivityTheory PositivityTheory.ThKR
open GlobalTheory.RealWeil PositivityTheory.RL.Up
variable {l : Type} [Fintype l]

theorem PositivityTheory.ThKR.real_smul_L2_coe (t : ℝ) (v : L2 l) : (t : ℂ) • v = t • v := by sorry
