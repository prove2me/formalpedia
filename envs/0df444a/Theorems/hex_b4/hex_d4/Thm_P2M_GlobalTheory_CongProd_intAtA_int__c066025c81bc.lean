-- Prove2me | Theorems.hex_b4.hex_d4.Thm_P2M_GlobalTheory_CongProd_intAtA_int__c066025c81bc
-- name    : P2M_GlobalTheory_CongProd_intAtA_int__c066025c81bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T05:48:13.246239+00:00
-- url     : https://prove2.me/theorems/b4d4c240-9b7a-5811-994c-e9155fb1de5e
-- title:
--   P2 M Global Theory Cong Prod int At A int  c066025c81bc: P2 M Global Theory Cong Prod int At A int  c066025c81bc
-- statement:
--   The P2 M Global Theory Cong Prod int At A int  c066025c81bc construction uses the P2 M Global Theory Cong Prod int At A int  c066025c81bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicMatrixCongruentOneAtPrimeMulOfBoth.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicMatrixCongruentOneAtPrimeMulOfBoth.lean#L40-L42

import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_4b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeMulOfBoth
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CongProd
open _root_.Formalism.L2.Col GlobalTheory.TwU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {P : HeightOneSpectrum (𝓞 E)}

theorem P2M_GlobalTheory_CongProd_intAtA_int__c066025c81bc (x : 𝓞 E) : IntAtA (F := F) P (iA F E (algebraMap (𝓞 E) E x)) := by sorry

alias «GlobalTheory».«CongProd».«intAtA_int₁» := P2M_GlobalTheory_CongProd_intAtA_int__c066025c81bc
