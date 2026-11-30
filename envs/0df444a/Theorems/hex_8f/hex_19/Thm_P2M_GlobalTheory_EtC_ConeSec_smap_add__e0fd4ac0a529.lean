-- Prove2me | Theorems.hex_8f.hex_19.Thm_P2M_GlobalTheory_EtC_ConeSec_smap_add__e0fd4ac0a529
-- name    : P2M_GlobalTheory_EtC_ConeSec_smap_add__e0fd4ac0a529
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:39:19.523271+00:00
-- url     : https://prove2.me/theorems/8f191c68-5d33-5692-924a-3b1e74be0e74
-- title:
--   P2 M Global Theory Et C Cone Sec smap add  e0fd4ac0a529: P2 M Global Theory Et C Cone Sec smap add  e0fd4ac0a529
-- statement:
--   The P2 M Global Theory Et C Cone Sec smap add  e0fd4ac0a529 construction uses the P2 M Global Theory Et C Cone Sec smap add  e0fd4ac0a529 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeLocallyExactOfComponentSections.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeLocallyExactOfComponentSections.lean#L31-L32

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

theorem P2M_GlobalTheory_EtC_ConeSec_smap_add__e0fd4ac0a529 {F G : Shv R} (a : F ⟶ G) {U : Scheme.{0}} (x y : Sec F U) :
    Sec.map a (x + y) = Sec.map a x + Sec.map a y := by sorry

alias «GlobalTheory».«EtC».«ConeSec».«smap_add'» := P2M_GlobalTheory_EtC_ConeSec_smap_add__e0fd4ac0a529
