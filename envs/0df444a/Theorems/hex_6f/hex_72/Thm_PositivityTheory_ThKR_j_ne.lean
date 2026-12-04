-- Prove2me | Theorems.hex_6f.hex_72.Thm_PositivityTheory_ThKR_j_ne
-- name    : PositivityTheory.ThKR.j_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:48:18.708606+00:00
-- url     : https://prove2.me/theorems/6f729365-0d7c-5f22-89a5-880c3cb13d2e
-- title:
--   Th KR: j ne
-- statement:
--   The Th KR construction uses the j ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L96-L97

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.ThKR.j_ne {f : Sch l} (hf : f ≠ 0) : schwartzToL2 l f ≠ 0 := by sorry
