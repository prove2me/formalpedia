-- Prove2me | Theorems.hex_cb.hex_c5.Thm_GlobalTheory_GaugeEx_GramDensity_continuousOn_integral_param
-- name    : GlobalTheory.GaugeEx.GramDensity.continuousOn_integral_param
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:28:06.724162+00:00
-- url     : https://prove2.me/theorems/cbc51ffd-c5f9-5a64-8a03-c323b1166f3f
-- title:
--   Gram Density: continuous On integral param
-- statement:
--   The Gram Density construction uses the continuous On integral param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramMapPairsContinuousDensityNearDiagonal.lean#L32-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramMapPairsContinuousDensityNearDiagonal.lean#L32-L52

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_94.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LrActScalar
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetConsColNeZero
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
import Definitions.hex_4b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
import Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompacts
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_4a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.GramDensity

theorem GlobalTheory.GaugeEx.GramDensity.continuousOn_integral_param {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (N : Measure X) [IsFiniteMeasureOnCompacts N]
    {C : Set P} (hC : IsCompact C) (Ψ Ψ' : P → X → X)
    (hΨ : ContinuousOn (Function.uncurry Ψ) (C ×ˢ Set.univ))
    (hΨ' : ContinuousOn (Function.uncurry Ψ') (C ×ˢ Set.univ))
    (hinv : ∀ p ∈ C, ∀ x, Ψ' p (Ψ p x) = x) (φ : X → ℝ) (hφ : Continuous φ)
    (hs : HasCompactSupport φ) :
    ContinuousOn (fun p => ∫ x, φ (Ψ p x) ∂N) C ∧ ∀ p ∈ C, Integrable (fun x => φ (Ψ p x)) N := by sorry
