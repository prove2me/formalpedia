-- Prove2me | Theorems.hex_67.hex_a9.Thm_GlobalTheory_card_le_card_pos_of_posDef
-- name    : GlobalTheory.card_le_card_pos_of_posDef
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:49.795601+00:00
-- url     : https://prove2.me/theorems/67a9ab27-8330-45f3-8f42-2fefd17b965a
-- title:
--   Global Theory: card le card pos of pos Def
-- statement:
--   The Global Theory construction uses the card le card pos of pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L320-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L320-L340

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.card_le_card_pos_of_posDef (d : n → ℝ) (Q : Matrix n m ℂ)
    (h : (Qᴴ * diagonal (fun k => (d k : ℂ)) * Q).PosDef) :
    Fintype.card m ≤ (Finset.univ.filter fun k => 0 < d k).card := by sorry
