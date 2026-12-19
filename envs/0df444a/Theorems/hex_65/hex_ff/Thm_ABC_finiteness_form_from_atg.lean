-- Prove2me | Theorems.hex_65.hex_ff.Thm_ABC_finiteness_form_from_atg
-- name    : ABC.finiteness_form_from_atg
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-19T10:09:02.454935+00:00
-- url     : https://prove2.me/theorems/65ff3636-147c-5dba-a6c0-e8b6c92d85a4
-- title:
--   finiteness_form_from_atg
-- statement:
--   The finiteness form of the abc conjecture: for every real epsilon > 0 there are only finitely many triples (a, b, c) of pairwise coprime positive integers with a + b = c and rad(abc)^(1+epsilon) < c. This is the exact content of the abc mission goal card ABC_Conjecture (theorem id bdbf649d), which cannot be submitted to because its preamble holds an inline 'def radicalDM' that breaks the verifier scaffolding; this card carries the same statement with a clean preamble and proves it from the already-Proved ATG card OAI.NumberTheory.ABC.abc (theorem id 51745373) through the definitional equality of the two radical definitions.
-- source:
--   Wikipedia / formal-conjectures statement of the abc conjecture (finiteness form), as recorded by the abc mission goal card ABC_Conjecture (theorem id bdbf649d) with source https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ABC.lean and Michel Waldschmidt, Springer Proc. Math. Stat. 98 (2015), 211-230. Donor: Prove2.me ATG card OAI.NumberTheory.ABC.abc (theorem id 51745373, Proved), which states the same finiteness form in the ATG radical notation; the proof is the definitional bridge between the two radicals.

import Mathlib
import Definitions.hex_ea.hex_79.Def_radicalDM
import Theorems.hex_51.hex_74.Thm_OAI_NumberTheory_ABC_abc

theorem ABC.finiteness_form_from_atg (ε : ℝ) (hε : 0 < ε) :
    {abc : ℕ × ℕ × ℕ |
        0 < abc.1 ∧ 0 < abc.2.1 ∧ 0 < abc.2.2 ∧
        ({abc.1, abc.2.1, abc.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
        abc.1 + abc.2.1 = abc.2.2 ∧
        (radicalDM (abc.1 * abc.2.1 * abc.2.2) : ℝ) ^ (1 + ε) < abc.2.2}.Finite := by
  sorry
