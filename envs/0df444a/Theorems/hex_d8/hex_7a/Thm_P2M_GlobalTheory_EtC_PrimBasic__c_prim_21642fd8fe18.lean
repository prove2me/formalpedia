-- Prove2me | Theorems.hex_d8.hex_7a.Thm_P2M_GlobalTheory_EtC_PrimBasic__c_prim_21642fd8fe18
-- name    : P2M_GlobalTheory_EtC_PrimBasic__c_prim_21642fd8fe18
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:15:47.329941+00:00
-- url     : https://prove2.me/theorems/d87ae040-0cf8-5d3f-9df0-a2ca4ebf9aaf
-- title:
--   P2 M Global Theory Et C Prim Basic  c prim 21642fd8fe18: P2 M Global Theory Et C Prim Basic  c prim 21642fd8fe18
-- statement:
--   The P2 M Global Theory Et C Prim Basic  c prim 21642fd8fe18 construction uses the P2 M Global Theory Et C Prim Basic  c prim 21642fd8fe18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootPowUnitSubProdProperties.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootPowUnitSubProdProperties.lean#L12-L13

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrimBasic
open Polynomial

theorem P2M_GlobalTheory_EtC_PrimBasic__c_prim_21642fd8fe18 (q : ℕ) [NeZero q] : IsPrimitiveRoot (μc q) q := by sorry

alias «GlobalTheory».«EtC».«PrimBasic».«μc_prim» := P2M_GlobalTheory_EtC_PrimBasic__c_prim_21642fd8fe18
