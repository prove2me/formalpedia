-- Prove2me | Theorems.hex_d8.hex_d2.Thm_P2M_GlobalTheory_EtC_ClsBasic_res__d_615093fc9ba7
-- name    : P2M_GlobalTheory_EtC_ClsBasic_res__d_615093fc9ba7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T14:55:12.446503+00:00
-- url     : https://prove2.me/theorems/d8d24814-63b3-583d-87f9-6d5b23b3d7fd
-- title:
--   P2 M Global Theory Et C Cls Basic res  d 615093fc9ba7: P2 M Global Theory Et C Cls Basic res  d 615093fc9ba7
-- statement:
--   The P2 M Global Theory Et C Cls Basic res  d 615093fc9ba7 construction uses the P2 M Global Theory Et C Cls Basic res  d 615093fc9ba7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimplicialCochainClassesBasicProperties.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimplicialCochainClassesBasicProperties.lean#L32-L38

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ClsBasic
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_ClsBasic_res__d_615093fc9ba7 (F : Shv R) : resι R F ≫ (res R F).d 0 1 = 0 := by sorry

alias «GlobalTheory».«EtC».«ClsBasic».«resι_d» := P2M_GlobalTheory_EtC_ClsBasic_res__d_615093fc9ba7
