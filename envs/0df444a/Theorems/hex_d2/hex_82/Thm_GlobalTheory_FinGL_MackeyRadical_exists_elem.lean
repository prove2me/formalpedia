-- Prove2me | Theorems.hex_d2.hex_82.Thm_GlobalTheory_FinGL_MackeyRadical_exists_elem
-- name    : GlobalTheory.FinGL.MackeyRadical.exists_elem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:52.480289+00:00
-- url     : https://prove2.me/theorems/d282b1c3-372d-5fbe-9f42-3861d8d57227
-- title:
--   Mackey Radical: exists elem
-- statement:
--   The Mackey Radical construction uses the exists elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoindEigenEqBotOfRootInUnipotentRadical.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoindEigenEqBotOfRootInUnipotentRadical.lean#L8-L14

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_5a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenEqBotOfRootInUnipotentRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.MackeyRadical

theorem GlobalTheory.FinGL.MackeyRadical.exists_elem {F : Type} [Field F] {r : ℕ} {i j : Fin r} (h : i ≠ j) (t : F) :
    ∃ g : GL (Fin r) F, ∀ k l, (g : Matrix (Fin r) (Fin r) F) k l =
      (1 : Matrix (Fin r) (Fin r) F) k l + if i = k ∧ j = l then t else 0 := by sorry
