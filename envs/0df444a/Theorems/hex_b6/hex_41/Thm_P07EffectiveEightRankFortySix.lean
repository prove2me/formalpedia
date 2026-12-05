-- Prove2me | Theorems.hex_b6.hex_41.Thm_P07EffectiveEightRankFortySix
-- name    : P07EffectiveEightRankFortySix
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:31:25.397107+00:00
-- url     : https://prove2.me/theorems/b6413c99-3fea-5881-9c47-e1c471d99179
-- title:
--   An effective eight-variable quartic with multiplication rank 46
-- statement:
--   Let $A=\mathbb F_2[x_0,\ldots,x_7]/(x_0^2,\ldots,x_7^2)$ and take
--   $$f=x_0x_1x_2x_3+ x_2x_3x_5x_6+ x_1x_4x_5x_6+ x_0x_2x_4x_7+ x_1x_3x_4x_7+ x_1x_2x_6x_7+ x_2x_4x_6x_7+ x_0x_5x_6x_7+ x_4x_5x_6x_7.$$
--   Multiplication by $f$ on $A$ has rank $46$. Its complementary dual quartic is
--   $$g=y_0y_1y_2y_3+ y_1y_2y_3y_4+ y_0y_1y_3y_5+ y_0y_3y_4y_5+ y_0y_2y_5y_6+ y_1y_3y_5y_6+ y_0y_2y_3y_7+ y_0y_1y_4y_7+ y_4y_5y_6y_7,$$
--   and contraction $v\mapsto\iota_v g$ has rank $8$. The formal statement also identifies all matrix coefficients in the squarefree basis. This is one explicit effective-eight-dimensional witness, not the full rank-spectrum theorem and not an Extended Frege lower bound.
--
--   **Formalization note.** The Lean doc comment for `witness46Terms` incorrectly says “three monomials” and “recorded”: this newly constructed witness has 9 monomials, as listed in the definition. The formal definition and proof are unchanged.
-- source:
--   New explicit witness independently generated for the P07 rank-spectrum study; background research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Definitions.hex_7d.hex_cb.Def_P07Effective8Rank46

theorem P07EffectiveEightRankFortySix :
    (∀ i j : Fin 256, P07MaxWitness.M i j =
      (if Nat.land j.val 15 = 0 ∧ Nat.lor j.val 15 = i.val then 1 else 0) +
      (if Nat.land j.val 108 = 0 ∧ Nat.lor j.val 108 = i.val then 1 else 0) +
      (if Nat.land j.val 114 = 0 ∧ Nat.lor j.val 114 = i.val then 1 else 0) +
      (if Nat.land j.val 149 = 0 ∧ Nat.lor j.val 149 = i.val then 1 else 0) +
      (if Nat.land j.val 154 = 0 ∧ Nat.lor j.val 154 = i.val then 1 else 0) +
      (if Nat.land j.val 198 = 0 ∧ Nat.lor j.val 198 = i.val then 1 else 0) +
      (if Nat.land j.val 212 = 0 ∧ Nat.lor j.val 212 = i.val then 1 else 0) +
      (if Nat.land j.val 225 = 0 ∧ Nat.lor j.val 225 = i.val then 1 else 0) +
      (if Nat.land j.val 240 = 0 ∧ Nat.lor j.val 240 = i.val then 1 else 0)) ∧
  P07MaxWitness.M.rank = 46 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses46.witness46ContractionLinear) = 8 := by sorry
