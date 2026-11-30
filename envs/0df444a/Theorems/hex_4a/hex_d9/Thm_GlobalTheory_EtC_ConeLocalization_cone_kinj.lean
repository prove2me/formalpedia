-- Prove2me | Theorems.hex_4a.hex_d9.Thm_GlobalTheory_EtC_ConeLocalization_cone_kinj
-- name    : GlobalTheory.EtC.ConeLocalization.cone_kinj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:07:10.786223+00:00
-- url     : https://prove2.me/theorems/4ad9d104-8c5e-5c2f-9a3d-c4e230a74133
-- title:
--   Cone Localization: cone kinj
-- statement:
--   The Cone Localization construction uses the cone kinj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyBijectiveOfSupportBijective.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyBijectiveOfSupportBijective.lean#L15-L24

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyMappingConeSecondVariableExactStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_ae.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonHypercohomologyOfLocallyExactOnSuppoStatement
import Definitions.hex_f7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeResolutionLocalChaseOnSupportStatement
import Definitions.hex_38.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeLocallyExactOfComponentSectionsStatement
import Definitions.hex_ec.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyBijectiveOfSupportBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConeLocalization

theorem GlobalTheory.EtC.ConeLocalization.cone_kinj (R : Type) [CommRing R] {F G : Shv R} (φ : F ⟶ G) :
    (mappingCone (resMap R φ)).IsKInjective := by sorry
