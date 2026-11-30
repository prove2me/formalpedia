-- Prove2me | Theorems.hex_97.hex_2e.Thm_GlobalTheory_rename_swap_eq_of_pderiv_eq
-- name    : GlobalTheory.rename_swap_eq_of_pderiv_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:53.708028+00:00
-- url     : https://prove2.me/theorems/972effed-0a4f-4c2f-9e12-dd42623bff03
-- title:
--   Global Theory: rename swap eq of pderiv eq
-- statement:
--   The Global Theory construction uses the rename swap eq of pderiv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapOfEqualPartials.lean#L30-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapOfEqualPartials.lean#L30-L83

import Mathlib
import Definitions.hex_13.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapOfEqualPartials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory

theorem GlobalTheory.rename_swap_eq_of_pderiv_eq : ∀ (n : ℕ) (i i' : Fin (n + 1)) (K : MvPolynomial (Fin (n + 1)) ℝ),
    pderiv i' K = pderiv i K → rename (Equiv.swap i i') K = K := by sorry
