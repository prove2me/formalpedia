-- Prove2me | Theorems.hex_b6.hex_9d.Thm_GlobalTheory_isAlgebraic_of_finiteType_of_comap_eq_bot
-- name    : GlobalTheory.isAlgebraic_of_finiteType_of_comap_eq_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:45:16.018106+00:00
-- url     : https://prove2.me/theorems/b69d004e-edeb-588f-bd55-bcda13227926
-- title:
--   Global Theory: is Algebraic of finite Type of comap eq bot
-- statement:
--   The Global Theory construction uses the is Algebraic of finite Type of comap eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgebraicOfFiniteTypeOfComapEqBot.lean#L7-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgebraicOfFiniteTypeOfComapEqBot.lean#L7-L80

import Mathlib
import Definitions.hex_97.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfFiniteTypeOfComapEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Algebra

theorem GlobalTheory.isAlgebraic_of_finiteType_of_comap_eq_bot
    (R S : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
    [FaithfulSMul R S] [Algebra.FiniteType R S]
    (h : ∀ Q : Ideal S, Q.IsPrime → Q.comap (algebraMap R S) = ⊥ → Q = ⊥) :
    Algebra.IsAlgebraic R S := by sorry
