-- Prove2me | Theorems.hex_d9.hex_ae.Thm_PositivityTheory_ThKR_quad_add
-- name    : PositivityTheory.ThKR.quad_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:49:00.641303+00:00
-- url     : https://prove2.me/theorems/d9ae159c-c598-534c-805b-b2d0f49767f6
-- title:
--   Th KR: quad add
-- statement:
--   The Th KR construction uses the quad add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L322-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L322-L324

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
import Theorems.hex_61.hex_96.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_quad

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
variable [DecidableEq l]

theorem PositivityTheory.ThKR.quad_add (X Y : Matrix (l ⊕ l) (l ⊕ l) ℝ) : quad (X + Y) = quad X + quad Y := by sorry
