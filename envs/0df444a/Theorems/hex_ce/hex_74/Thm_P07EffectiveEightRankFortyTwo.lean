-- Prove2me | Theorems.hex_ce.hex_74.Thm_P07EffectiveEightRankFortyTwo
-- name    : P07EffectiveEightRankFortyTwo
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:22:08.532272+00:00
-- url     : https://prove2.me/theorems/ce74b675-ce29-5497-99b0-68e544399699
-- title:
--   An effective eight-variable quartic with multiplication rank 42
-- statement:
--   Let $A=\mathbb F_2[x_0,\ldots,x_7]/(x_0^2,\ldots,x_7^2)$ and take
--   $$f=x_0x_3x_4x_5+ x_2x_3x_4x_6+ x_0x_1x_5x_6+ x_1x_2x_4x_7+ x_1x_3x_6x_7.$$
--   Multiplication by $f$ on $A$ has rank $42$. Its complementary dual quartic is
--   $$g=y_0y_2y_4y_5+ y_0y_3y_5y_6+ y_2y_3y_4y_7+ y_0y_1y_5y_7+ y_1y_2y_6y_7,$$
--   and contraction $v\mapsto\iota_v g$ has rank $8$. The formal statement also identifies all matrix coefficients in the squarefree basis. This is one explicit effective-eight-dimensional witness, not the full rank-spectrum theorem and not an Extended Frege lower bound.
--
--   **Formalization note.** The Lean doc comment for `witness42Terms` incorrectly says “three monomials” and “recorded”: this newly constructed witness has 5 monomials, as listed in the definition. The formal definition and proof are unchanged.
-- source:
--   New explicit witness independently generated for the P07 rank-spectrum study; background research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Definitions.hex_02.hex_16.Def_P07Effective8Rank42

theorem P07EffectiveEightRankFortyTwo :
  (∀ i j : Fin 256, P07FullWitness42.multiplicationMatrix i j =
      (if Nat.land j.val 57 = 0 ∧ Nat.lor j.val 57 = i.val then 1 else 0) +
      (if Nat.land j.val 92 = 0 ∧ Nat.lor j.val 92 = i.val then 1 else 0) +
      (if Nat.land j.val 99 = 0 ∧ Nat.lor j.val 99 = i.val then 1 else 0) +
      (if Nat.land j.val 150 = 0 ∧ Nat.lor j.val 150 = i.val then 1 else 0) +
      (if Nat.land j.val 202 = 0 ∧ Nat.lor j.val 202 = i.val then 1 else 0)) ∧
  P07FullWitness42.multiplicationMatrix.rank = 42 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses42.witness42ContractionLinear) = 8 := by sorry
