-- Prove2me | Theorems.hex_a3.hex_9c.Thm_P2M_GlobalTheory_EtC_ClsSpec_d_res__58e7b12ecf60
-- name    : P2M_GlobalTheory_EtC_ClsSpec_d_res__58e7b12ecf60
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:24.864128+00:00
-- url     : https://prove2.me/theorems/a39c8450-5a6f-5758-b863-d802f085fda1
-- title:
--   P2 M Global Theory Et C Cls Spec d res  58e7b12ecf60: P2 M Global Theory Et C Cls Spec d res  58e7b12ecf60
-- statement:
--   The P2 M Global Theory Et C Cls Spec d res  58e7b12ecf60 construction uses the P2 M Global Theory Et C Cls Spec d res  58e7b12ecf60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleCocycleFirstChernClassTateTwist.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleCocycleFirstChernClassTateTwist.lean#L51-L59

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.ClsSpec
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_ClsSpec_d_res__58e7b12ecf60 (F : Shv R) {U : Scheme.{0}} (a : Sec F U) : Sec.map ((res R F).d 0 1) (Sec.map (resι R F) a) = 0 := by sorry

alias «GlobalTheory».«EtC».«ClsSpec».«d_resι» := P2M_GlobalTheory_EtC_ClsSpec_d_res__58e7b12ecf60
