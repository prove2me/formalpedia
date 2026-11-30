-- Prove2me | Theorems.hex_b1.hex_32.Thm_P2M_GlobalTheory_EtC_ConeSec_smap_neg__a874aa5f9964
-- name    : P2M_GlobalTheory_EtC_ConeSec_smap_neg__a874aa5f9964
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:39:22.233182+00:00
-- url     : https://prove2.me/theorems/b132e9e3-454d-54c2-8922-0c6862f61dbd
-- title:
--   P2 M Global Theory Et C Cone Sec smap neg  a874aa5f9964: P2 M Global Theory Et C Cone Sec smap neg  a874aa5f9964
-- statement:
--   The P2 M Global Theory Et C Cone Sec smap neg  a874aa5f9964 construction uses the P2 M Global Theory Et C Cone Sec smap neg  a874aa5f9964 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeLocallyExactOfComponentSections.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeLocallyExactOfComponentSections.lean#L34-L35

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyMappingConeSecondVariableExactStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_ae.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonHypercohomologyOfLocallyExactOnSuppoStatement
import Definitions.hex_31.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeLocallyExactOfComponentSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConeSec
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_ConeSec_smap_neg__a874aa5f9964 {F G : Shv R} (a : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map a (-x) = -Sec.map a x := by sorry

alias «GlobalTheory».«EtC».«ConeSec».«smap_neg'» := P2M_GlobalTheory_EtC_ConeSec_smap_neg__a874aa5f9964
