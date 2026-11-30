-- Prove2me | Theorems.hex_55.hex_56.Thm_GlobalTheory_AmpCoset_hsNormSq_ampJ_translate
-- name    : GlobalTheory.AmpCoset.hsNormSq_ampJ_translate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:21:59.688694+00:00
-- url     : https://prove2.me/theorems/555692dc-380d-5d49-b178-9cbc71b6918e
-- title:
--   Amp Coset: hs Norm Sq amp J translate
-- statement:
--   The Amp Coset construction uses the hs Norm Sq amp J translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsNormSqAmplitudeDoubleCosetInvariant.lean#L189-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsNormSqAmplitudeDoubleCosetInvariant.lean#L189-L206

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_3e.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCosetStatement
import Definitions.hex_e6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselAmplitudeIndependentOfQuotientMeasureStatement
import Definitions.hex_b9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoicesStatement
import Definitions.hex_d6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverage
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCharactersAgreeCommonStabiliser
import Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_5b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsNormSqAmplitudeDoubleCosetInvariant
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.AmpCoset
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem GlobalTheory.AmpCoset.hsNormSq_ampJ_translate [CompleteSpace Wp] {ν : Measure (Mt k r)} (hν : ∀ᵐ x ∂ν, Matrix.of x ∈ GG k r) (c : ℝ)
    {Φ : Mat k r → Wp} {Φ' : Mat k r → Wq} {γ a a' : Mat k r} (hγ : γ ∈ GG k r) (ha' : IsUnit a'.det)
    (U : Wp ≃ₗᵢ[ℂ] Wp) (V : Wq ≃ₗᵢ[ℂ] Wq) (hU : ∀ g ∈ GG k r, Φ (a * g) = U (Φ g))
    (hV : ∀ g ∈ GG k r, Φ' (a' * g) = V (Φ' g)) :
    hsNormSq (ampJ (ν.map (lmulM a')) c Φ Φ' (a * γ * a'⁻¹)) = hsNormSq (ampJ ν c Φ Φ' γ) := by sorry
