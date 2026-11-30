-- Prove2me | Theorems.hex_b1.hex_e7.Thm_Sendov_card_mul_le_sum
-- name    : Sendov.card_mul_le_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:58:42.553801+00:00
-- url     : https://prove2.me/theorems/b1e7bf2c-cb26-5a19-8937-0783ed4d0576
-- title:
--   Sendov: card mul le sum
-- statement:
--   The Sendov construction uses the card mul le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Boundary.lean#L124-L135
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Boundary.lean#L124-L135

import Definitions.hex_80.hex_f2.Def_Sendov_Counterexample_Factor
import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
import Definitions.hex_d4.hex_bd.Def_Sendov_Analytic_Jsum
import Definitions.hex_35.hex_86.Def_Sendov_Boundary
set_option autoImplicit false
open Sendov
open Polynomial

theorem Sendov.card_mul_le_sum (c : ℝ) : ∀ (s : Multiset ℝ), (∀ x ∈ s, c ≤ x) →
    (s.card : ℝ) * c ≤ s.sum := by sorry
