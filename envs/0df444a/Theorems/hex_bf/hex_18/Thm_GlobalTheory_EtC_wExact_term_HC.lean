-- Prove2me | Theorems.hex_bf.hex_18.Thm_GlobalTheory_EtC_wExact_term_HC
-- name    : GlobalTheory.EtC.wExact_term_HC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:24.721104+00:00
-- url     : https://prove2.me/theorems/bf18ce14-4db5-592a-b201-c70cb24c65a5
-- title:
--   Et C: w Exact term HC
-- statement:
--   The Et C construction uses the w Exact term HC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexFunctorDegreeTermAugmentedExactResolution.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexFunctorDegreeTermAugmentedExactResolution.lean#L13-L22

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HCXBijectiveStatement
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicPropertiStatement
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WExactPreadditiveYonedaOfInjective
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactAtOfProd
import Definitions.hex_64.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFunctorDegreeTermAugmentedExactResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.wExact_term_HC (R : Type) [CommRing R] (F : Shv R) (T : Type 1) [Category.{0} T]
    (Φ : T ⥤ Spcᵒᵖ) (U : T) (X : CosimplicialObject T) (a : (CosimplicialObject.const T).obj U ⟶ X)
    (h : Hyp R Φ a) (n : ℤ) : WExact (term (Φ ⋙ HC R F) n) a := by sorry
