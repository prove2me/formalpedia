-- Prove2me | Theorems.hex_71.hex_e0.Thm_PositivityTheory_ThKR_delta_zero
-- name    : PositivityTheory.ThKR.delta_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:48:02.662391+00:00
-- url     : https://prove2.me/theorems/71e02eda-0317-5ef2-9e59-7447623c65bb
-- title:
--   Th KR: delta zero
-- statement:
--   The Th KR construction uses the delta zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L101-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L101-L155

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

theorem PositivityTheory.ThKR.delta_zero {G : Type} [Group G] [TopologicalSpace G] (A : G →* (Sch l →L[ℂ] Sch l))
    (hw : ∀ (T : Sch l →L[ℂ] ℂ) f, Continuous fun g => T (A g f)) (hc : ∀ g, Conf (A g)) (k : ℝ → G) (k0 : k 0 = 1)
    (hk : Tendsto (fun n : ℕ => k (n : ℝ)⁻¹ ^ n) atTop (𝓝 1)) (d : ℂ)
    (hd : ∀ f, HasDerivAt (fun t => schwartzToL2 l (A (k t) f)) (d • schwartzToL2 l f) 0) : cexp d = 1 := by sorry
