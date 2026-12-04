-- Prove2me | Theorems.hex_97.hex_ad.Thm_PositivityTheory_ThKR_tele_lim
-- name    : PositivityTheory.ThKR.tele_lim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:48:30.92554+00:00
-- url     : https://prove2.me/theorems/97ad6ee8-46f3-5c77-93f4-a42290194b67
-- title:
--   Th KR: tele lim
-- statement:
--   The Th KR construction uses the tele lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L42-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L42-L66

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
variable {𝕜 V B : Type} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [NormedAddCommGroup B] [NormedSpace 𝕜 B]

theorem PositivityTheory.ThKR.tele_lim (j : V →ₗ[𝕜] B) (L : ℝ → V →ₗ[𝕜] V) (μ : ℝ → 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ v, ‖j (L t v)‖ ≤ (1 + C * |t|) * ‖j v‖) ∧ ‖μ t‖ ≤ 1 + C * |t|) (f : V)
    (ho : (fun t => j (L t f) - μ t • j f) =o[𝓝 0] fun t => t) :
    Tendsto (fun n : ℕ => j ((L (n : ℝ)⁻¹)^[n] f) - μ (n : ℝ)⁻¹ ^ n • j f) atTop (𝓝 0) := by sorry
