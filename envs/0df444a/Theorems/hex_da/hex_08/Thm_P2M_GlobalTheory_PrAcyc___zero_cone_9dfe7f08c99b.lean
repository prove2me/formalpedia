-- Prove2me | Theorems.hex_da.hex_08.Thm_P2M_GlobalTheory_PrAcyc___zero_cone_9dfe7f08c99b
-- name    : P2M_GlobalTheory_PrAcyc___zero_cone_9dfe7f08c99b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:16.402372+00:00
-- url     : https://prove2.me/theorems/da0835f1-8bcf-5255-bfc0-8dbf52ed227e
-- title:
--   P2 M Global Theory Pr Acyc   zero cone 9dfe7f08c99b: P2 M Global Theory Pr Acyc   zero cone 9dfe7f08c99b
-- statement:
--   The P2 M Global Theory Pr Acyc   zero cone 9dfe7f08c99b construction uses the P2 M Global Theory Pr Acyc   zero cone 9dfe7f08c99b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L26-L29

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

theorem P2M_GlobalTheory_PrAcyc___zero_cone_9dfe7f08c99b {p N : ℕ} (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) :
    SimplexCategory.δ 0 ≫ cone a = a := by sorry

alias «GlobalTheory».«PrAcyc».«δ_zero_cone» := P2M_GlobalTheory_PrAcyc___zero_cone_9dfe7f08c99b
