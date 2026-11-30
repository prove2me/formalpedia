-- Prove2me | Theorems.hex_5a.hex_88.Thm_GlobalTheory_EtC_PrimBasic_nthRoots_eq
-- name    : GlobalTheory.EtC.PrimBasic.nthRoots_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:16:26.629516+00:00
-- url     : https://prove2.me/theorems/5a88f019-2b89-5455-8162-8ddb1626e439
-- title:
--   Prim Basic: nth Roots eq
-- statement:
--   The Prim Basic construction uses the nth Roots eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootPowUnitSubProdProperties.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootPowUnitSubProdProperties.lean#L35-L45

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

theorem GlobalTheory.EtC.PrimBasic.nthRoots_eq (q : ℕ) [NeZero q] :
    nthRootsFinset q (1 : ℂ) = (Finset.range q).image (fun a => μc q ^ a) := by sorry
