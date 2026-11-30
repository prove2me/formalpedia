-- Prove2me | Theorems.hex_68.hex_c2.Thm_P2M_GlobalTheory_CMPrimeIdele_Comparison__conj_82669e03c325
-- name    : P2M_GlobalTheory_CMPrimeIdele_Comparison__conj_82669e03c325
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:29.773475+00:00
-- url     : https://prove2.me/theorems/68c2f32f-d1ac-53c0-a81d-286d098ba6c4
-- title:
--   P2 M Global Theory CMPrime Idele Comparison  conj 82669e03c325: P2 M Global Theory CMPrime Idele Comparison  conj 82669e03c325
-- statement:
--   The P2 M Global Theory CMPrime Idele Comparison  conj 82669e03c325 construction uses the P2 M Global Theory CMPrime Idele Comparison  conj 82669e03c325 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsPrimeIdemOfComp.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsPrimeIdemOfComp.lean#L153-L162

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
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

theorem P2M_GlobalTheory_CMPrimeIdele_Comparison__conj_82669e03c325 (hσ : IsCMExt F E σ) {P : HeightOneSpectrum (𝓞 E)} {e : AE F E} (h : Comparison₂ P e) :
    Comparison₂ (cP hσ P) (cA σ e) := by sorry

alias «GlobalTheory».«CMPrimeIdele».«Comparison₂».«conj» := P2M_GlobalTheory_CMPrimeIdele_Comparison__conj_82669e03c325
