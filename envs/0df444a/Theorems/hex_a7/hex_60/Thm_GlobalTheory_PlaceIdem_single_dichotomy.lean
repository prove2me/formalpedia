-- Prove2me | Theorems.hex_a7.hex_60.Thm_GlobalTheory_PlaceIdem_single_dichotomy
-- name    : GlobalTheory.PlaceIdem.single_dichotomy
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:20:03.589128+00:00
-- url     : https://prove2.me/theorems/a7606b5a-6e61-5c34-9390-1207e13aa855
-- title:
--   Place Idem: single dichotomy
-- statement:
--   The Place Idem construction uses the single dichotomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinitePlaceIdempotentBaseChangeAdeles.lean#L70-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinitePlaceIdempotentBaseChangeAdeles.lean#L70-L152

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceIdem
variable {E : Type} [Field E] [NumberField E]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem GlobalTheory.PlaceIdem.single_dichotomy (σ : E ≃ₐ[F] E) (hr : Module.finrank F E = 2) (hσ : σ ≠ 1) (hσσ : ∀ x, σ (σ x) = x)
    (c : Af E →+* Af E) (hcc : ∀ a, c (c a) = a)
    (hc : ∀ x, c (algebraMap E (Af E) x) = algebraMap E (Af E) (σ x))
    (hint : ∀ a : Af E, (∀ Q, Valued.v (a Q) ≤ 1) → ∀ Q, Valued.v (c a Q) ≤ 1)
    (P : HeightOneSpectrum (𝓞 E)) (η : Af E) (hη : c η = η)
    (h1 : ∀ Q : HeightOneSpectrum (𝓞 E), Q.under (𝓞 F) = P.under (𝓞 F) → η Q = 1)
    (h0 : ∀ Q : HeightOneSpectrum (𝓞 E), Q.under (𝓞 F) ≠ P.under (𝓞 F) → η Q = 0) :
    (singleV E P 1 * c (singleV E P 1) = 0 ∧ singleV E P 1 + c (singleV E P 1) = η) ∨ singleV E P 1 = η := by sorry
