-- Prove2me | Theorems.hex_d7.hex_d9.Thm_GlobalTheory_CompanionTheory_BurnsideU_mem_of_irred
-- name    : GlobalTheory.CompanionTheory.BurnsideU.mem_of_irred
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:46.993546+00:00
-- url     : https://prove2.me/theorems/d7d9b976-5493-4268-8c49-de108d321d35
-- title:
--   Burnside U: mem of irred
-- statement:
--   The Burnside U construction uses the mem of irred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfIrred.lean#L7-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfIrred.lean#L7-L48

import Mathlib
import Definitions.hex_06.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfIrred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BurnsideU

theorem GlobalTheory.CompanionTheory.BurnsideU.mem_of_irred {K : Type u} {V : Type v} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Subalgebra K (Module.End K V))
    (hirr : ∀ N : Submodule K V, (∀ f ∈ S, ∀ v ∈ N, f v ∈ N) → N = ⊥ ∨ N = ⊤)
    (f : Module.End K V) : f ∈ S := by sorry
