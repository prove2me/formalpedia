-- Prove2me | Theorems.hex_55.hex_d9.Thm_GlobalTheory_CMPrimeIdele_place_comp
-- name    : GlobalTheory.CMPrimeIdele.place_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:45:03.666261+00:00
-- url     : https://prove2.me/theorems/55d9c336-eb77-5673-b482-0a657ac816fc
-- title:
--   CMPrime Idele: place comp
-- statement:
--   The CMPrime Idele construction uses the place comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsPrimeIdemOfComp.lean#L287-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsPrimeIdemOfComp.lean#L287-L297

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}
variable {Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E}
variable (hΦ : Comp Φ)
include hΦ

theorem GlobalTheory.CMPrimeIdele.place_comp {v : HeightOneSpectrum (𝓞 F)} {ε : AF F} (h : IsPlaceIdem F v ε) :
    infPart F E (algebraMap _ (AE F E) ε) = 0 ∧
    (∀ Q : HeightOneSpectrum (𝓞 E), Q.under (𝓞 F) = v → Φ (algebraMap _ _ ε) Q = 1) ∧
    (∀ Q : HeightOneSpectrum (𝓞 E), Q.under (𝓞 F) ≠ v → Φ (algebraMap _ _ ε) Q = 0) := by sorry
