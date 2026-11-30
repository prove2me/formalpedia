-- Prove2me | Theorems.hex_6e.hex_18.Thm_GlobalTheory_Amp_DegSide_tail
-- name    : GlobalTheory.Amp.DegSide.tail
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:47:42.902391+00:00
-- url     : https://prove2.me/theorems/6e18255d-2bcb-5c48-9a2d-9bf800e42967
-- title:
--   Deg Side: tail
-- statement:
--   The Deg Side construction uses the tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplificationDegenerateSidePieceBound.lean#L82-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplificationDegenerateSidePieceBound.lean#L82-L109

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_a1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetNotGG
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqSmulOfTwoSided
import Definitions.hex_16.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreVolumeNormalFormStabiliserStatement
import Definitions.hex_9b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymmStatement
import Definitions.hex_36.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoSidedSizeFunctionPosInvariantContinuousStatement
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberNormalizedInvarianceStatement
import Definitions.hex_59.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagGramNumberNormalizedIndicatorStatement
import Definitions.hex_e7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegralStatement
import Definitions.hex_72.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideUnfoldingStatement
import Definitions.hex_6d.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplificationDegenerateSidePieceBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.DegSide
variable {k r : ℕ}

theorem GlobalTheory.Amp.DegSide.tail {Wq : Type} [NormedAddCommGroup Wq] {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
    {ν : Measure (Mt k r)} {Φ : Mat k r → Wq} {q : ℕ} {H₁ : ℝ} (hH : 1 ≤ H₁) (ht : TailBd z ν Φ q H₁) (i : ℕ)
    {Q : Set (Mt k r)} (hQ : MeasurableSet Q) (hsub : ∀ x ∈ Q, i = 0 ∨ 2 ^ i * H₁ < Sg2 k r z (Matrix.of x)) :
    ∫⁻ x in Q, (‖Φ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2 ∂ν ≤
      ENNReal.ofReal ((4 * r + 4) * ((2 ^ i : ℝ) ^ (2 * q))⁻¹) * l2SG ν Φ := by sorry
