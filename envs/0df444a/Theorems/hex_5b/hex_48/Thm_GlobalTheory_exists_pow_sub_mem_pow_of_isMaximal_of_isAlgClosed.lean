-- Prove2me | Theorems.hex_5b.hex_48.Thm_GlobalTheory_exists_pow_sub_mem_pow_of_isMaximal_of_isAlgClosed
-- name    : GlobalTheory.exists_pow_sub_mem_pow_of_isMaximal_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:25:44.424348+00:00
-- url     : https://prove2.me/theorems/5b48ceab-c729-49e4-b742-fea360489b16
-- title:
--   Global Theory: exists pow sub mem pow of is Maximal of is Alg Closed
-- statement:
--   The Global Theory construction uses the exists pow sub mem pow of is Maximal of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed.lean#L20-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed.lean#L20-L65

import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_88.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.exists_pow_sub_mem_pow_of_isMaximal_of_isAlgClosed (k B : Type) [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (q : ℕ) (hq : IsUnit (q : k))
    (P : Ideal B) [hP : P.IsMaximal] (b : B) (hb : b ∉ P) :
    ∀ m : ℕ, ∃ r : B, b - r ^ q ∈ P ^ (m + 1) := by sorry
