-- Prove2me | Theorems.hex_4e.hex_9a.Thm_PositivityTheory_ThKR_strong
-- name    : PositivityTheory.ThKR.strong
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:48:47.248943+00:00
-- url     : https://prove2.me/theorems/4e9a54c3-3e39-5c83-920e-16c9d9087456
-- title:
--   Th KR: strong
-- statement:
--   The Th KR construction uses the strong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L218-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L218-L243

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

theorem PositivityTheory.ThKR.strong (S : ℝ → Sch l →L[ℂ] Sch l) (Q : Sch l →L[ℂ] Sch l) (S0 : S 0 = 1) (Sm : ∀ t u, S (t + u) = S t * S u)
    (h : ∀ (T : Sch l →L[ℂ] ℂ) f, HasDerivAt (fun t => T (S t f)) (T (Q f)) 0) (f : Sch l) :
    HasDerivAt (fun t => schwartzToL2 l (S t f)) (schwartzToL2 l (Q f)) 0 := by sorry
