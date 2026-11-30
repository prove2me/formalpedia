-- Prove2me | Theorems.hex_82.hex_10.Thm_P2M_GlobalTheory_PrAcyc___succ_cone_0cd39a766e1e
-- name    : P2M_GlobalTheory_PrAcyc___succ_cone_0cd39a766e1e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:15.234189+00:00
-- url     : https://prove2.me/theorems/82104851-c1cd-5dcc-8d19-e76cc266b48a
-- title:
--   P2 M Global Theory Pr Acyc   succ cone 0cd39a766e1e: P2 M Global Theory Pr Acyc   succ cone 0cd39a766e1e
-- statement:
--   The P2 M Global Theory Pr Acyc   succ cone 0cd39a766e1e construction uses the P2 M Global Theory Pr Acyc   succ cone 0cd39a766e1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L31-L39

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_19.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardSimplexFacePairsAcyclicPositiveDegree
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
open GlobalTheory GlobalTheory.PrAcyc

theorem P2M_GlobalTheory_PrAcyc___succ_cone_0cd39a766e1e {p N : ℕ} (a : SimplexCategory.mk (p + 1) ⟶ SimplexCategory.mk N) (i : Fin (p + 2)) :
    SimplexCategory.δ i.succ ≫ cone a = cone (SimplexCategory.δ i ≫ a) := by sorry

alias «GlobalTheory».«PrAcyc».«δ_succ_cone» := P2M_GlobalTheory_PrAcyc___succ_cone_0cd39a766e1e
