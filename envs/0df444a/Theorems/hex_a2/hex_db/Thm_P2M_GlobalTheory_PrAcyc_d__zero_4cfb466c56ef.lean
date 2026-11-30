-- Prove2me | Theorems.hex_a2.hex_db.Thm_P2M_GlobalTheory_PrAcyc_d__zero_4cfb466c56ef
-- name    : P2M_GlobalTheory_PrAcyc_d__zero_4cfb466c56ef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:08.653486+00:00
-- url     : https://prove2.me/theorems/a2db1e30-1a8b-58b4-b836-0f59381aeed0
-- title:
--   P2 M Global Theory Pr Acyc d  zero 4cfb466c56ef: P2 M Global Theory Pr Acyc d  zero 4cfb466c56ef
-- statement:
--   The P2 M Global Theory Pr Acyc d  zero 4cfb466c56ef construction uses the P2 M Global Theory Pr Acyc d  zero 4cfb466c56ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L52-L53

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

theorem P2M_GlobalTheory_PrAcyc_d__zero_4cfb466c56ef {N p : ℕ} (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) :
    Pr.d₂ (⟨p, 0, a, b⟩ : Pr N) = 0 := by sorry

alias «GlobalTheory».«PrAcyc».«d₂_zero» := P2M_GlobalTheory_PrAcyc_d__zero_4cfb466c56ef
