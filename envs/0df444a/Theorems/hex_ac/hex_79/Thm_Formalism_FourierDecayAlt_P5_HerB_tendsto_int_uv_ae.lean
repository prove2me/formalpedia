-- Prove2me | Theorems.hex_ac.hex_79.Thm_Formalism_FourierDecayAlt_P5_HerB_tendsto_int_uv_ae
-- name    : Formalism.FourierDecayAlt.P5.HerB.tendsto_int_uv_ae
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:04:26.292897+00:00
-- url     : https://prove2.me/theorems/ac7933c9-3349-5d7f-a54b-288e9b41ab18
-- title:
--   Her B: tendsto int uv ae
-- statement:
--   The Her B construction uses the tendsto int uv ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormCDZPsiCLe.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormCDZPsiCLe.lean#L14-L31

import Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
import Definitions.hex_3e.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem Formalism.FourierDecayAlt.P5.HerB.tendsto_int_uv_ae (I J : α → ℂ) (hI : Integrable I μ) (hJ : Integrable J μ) (u v : ℕ → α → ℂ) (M : ℝ)
    (hum : ∀ n, AEStronglyMeasurable (u n) μ) (hvm : ∀ n, AEStronglyMeasurable (v n) μ)
    (hu : ∀ n x, ‖u n x‖ ≤ 1) (hv : ∀ n x, ‖v n x‖ ≤ M) (hl : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, u n x = 1 ∧ v n x = 0) :
    Tendsto (fun n => ∫ x, (u n x * I x + v n x * J x) ∂μ) atTop (𝓝 (∫ x, I x ∂μ)) := by sorry
