-- Prove2me | Theorems.hex_52.hex_12.Thm_GlobalTheory_PiCoord_lintegral_pi_prod
-- name    : GlobalTheory.PiCoord.lintegral_pi_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:21:57.705688+00:00
-- url     : https://prove2.me/theorems/5212ceea-d1a3-4806-8df9-8a12916c93f0
-- title:
--   Pi Coord: lintegral pi prod
-- statement:
--   The Pi Coord construction uses the lintegral pi prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralPiProdTwo.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralPiProdTwo.lean#L34-L48

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.PiCoord

theorem GlobalTheory.PiCoord.lintegral_pi_prod {ι E : Type*} [Fintype ι] [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (f : ι → E → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → E, ∏ i, f i (x i) ∂(Measure.pi fun _ => μ) = ∏ i, ∫⁻ t, f i t ∂μ := by sorry
