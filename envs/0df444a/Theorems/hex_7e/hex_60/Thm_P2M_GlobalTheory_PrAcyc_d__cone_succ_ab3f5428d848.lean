-- Prove2me | Theorems.hex_7e.hex_60.Thm_P2M_GlobalTheory_PrAcyc_d__cone_succ_ab3f5428d848
-- name    : P2M_GlobalTheory_PrAcyc_d__cone_succ_ab3f5428d848
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:05.495499+00:00
-- url     : https://prove2.me/theorems/7e60eac0-8a1a-59be-b365-44d336bb512a
-- title:
--   P2 M Global Theory Pr Acyc d  cone succ ab3f5428d848: P2 M Global Theory Pr Acyc d  cone succ ab3f5428d848
-- statement:
--   The P2 M Global Theory Pr Acyc d  cone succ ab3f5428d848 construction uses the P2 M Global Theory Pr Acyc d  cone succ ab3f5428d848 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L85-L92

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

theorem P2M_GlobalTheory_PrAcyc_d__cone_succ_ab3f5428d848 {N p s : ℕ} (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk (s + 1) ⟶ SimplexCategory.mk N) :
    Pr.d₂ (⟨p, s + 1 + 1, a, cone b⟩ : Pr N) = Finsupp.single (⟨p, s + 1, a, b⟩ : Pr N) 1 -
      ∑ j : Fin (s + 2), ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (⟨p, s + 1, a, cone (SimplexCategory.δ j ≫ b)⟩ : Pr N) 1 := by sorry

alias «GlobalTheory».«PrAcyc».«d₂_cone_succ» := P2M_GlobalTheory_PrAcyc_d__cone_succ_ab3f5428d848
