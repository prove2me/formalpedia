-- Prove2me | Theorems.hex_b9.hex_6f.Thm_GlobalTheory_CompanionTheory_SiegelND_ThetaGlue_meanC_thetaS_of_lintegral
-- name    : GlobalTheory.CompanionTheory.SiegelND.ThetaGlue.meanC_thetaS_of_lintegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:17:45.327984+00:00
-- url     : https://prove2.me/theorems/b96fa666-56f6-5f08-bfc9-a0ffab641ec2
-- title:
--   Theta Glue: mean C theta S of lintegral
-- statement:
--   The Theta Glue construction uses the mean C theta S of lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameIntegralEqThetaPartNondegenerate.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameIntegralEqThetaPartNondegenerate.lean#L20-L46

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_56.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftInvSubtypeSum
import Definitions.hex_09.hex_00.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelMeanValueIntegrable
import Definitions.hex_08.hex_0a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaMeasureIntegralFormula
import Definitions.hex_92.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuotMeasureEqSmul
import Definitions.hex_b4.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqThetaPartNondegenerate
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.ThetaGlue
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SiegelND.ThetaGlue.meanC_thetaS_of_lintegral (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) {M n : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) (μ : Measure (HA (AF F) σ J))
    (𝓕 : Set (HA (AF F) σ J)) (S : Set (Fin n → Fin M → E))
    (Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ) (hm : Measurable Φ)
    (hfin : ∫⁻ h in 𝓕, ∑' x : S, ‖Φ (actW (AF F) σ J h⁻¹ (ratTup (AF F) (x : Fin n → Fin M → E)))‖ₑ ∂μ < ⊤) :
    meanC μ 𝓕 (thetaS F E σ M J Φ S) = ∫ X, Φ X ∂(thetaMeas σ J μ 𝓕 S) := by sorry
