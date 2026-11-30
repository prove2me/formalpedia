-- Prove2me | Theorems.hex_c2.hex_e1.Thm_GlobalTheory_EtC_PrimBasic_C_prod_coprime
-- name    : GlobalTheory.EtC.PrimBasic.C_prod_coprime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:16:17.850693+00:00
-- url     : https://prove2.me/theorems/c2e1884e-dbab-5e6a-911e-df6dae63ab0a
-- title:
--   Prim Basic: C prod coprime
-- statement:
--   The Prim Basic construction uses the C prod coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootPowUnitSubProdProperties.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootPowUnitSubProdProperties.lean#L69-L72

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

theorem GlobalTheory.EtC.PrimBasic.C_prod_coprime (q : ℕ) [NeZero q] :
    ∏ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (X - C (μc q ^ a)) = cyclotomic q ℂ := by sorry
