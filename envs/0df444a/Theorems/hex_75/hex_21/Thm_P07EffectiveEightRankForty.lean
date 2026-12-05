-- Prove2me | Theorems.hex_75.hex_21.Thm_P07EffectiveEightRankForty
-- name    : P07EffectiveEightRankForty
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:20:38.826202+00:00
-- url     : https://prove2.me/theorems/75219011-6215-5c8d-ae72-f3deff1dc05d
-- title:
--   An effective eight-variable quartic with multiplication rank 40
-- statement:
--   Let $A=\mathbb F_2[x_0,\ldots,x_7]/(x_0^2,\ldots,x_7^2)$ and take
--   $$f=x_0x_1x_2x_3+ x_1x_4x_5x_6+ x_2x_3x_4x_7+ x_0x_3x_5x_7+ x_2x_5x_6x_7.$$
--   Multiplication by $f$ on $A$ has rank $40$. Its complementary dual quartic is
--   $$g=y_0y_1y_3y_4+ y_1y_2y_4y_6+ y_0y_1y_5y_6+ y_0y_2y_3y_7+ y_4y_5y_6y_7,$$
--   and contraction $v\mapsto\iota_v g$ has rank $8$. The formal statement also identifies all matrix coefficients in the squarefree basis. This is one explicit effective-eight-dimensional witness, not the full rank-spectrum theorem and not an Extended Frege lower bound.
--
--   **Formalization note.** The Lean doc comment for `witness40Terms` incorrectly says “three monomials” and “recorded”: this newly constructed witness has 5 monomials, as listed in the definition. The formal definition and proof are unchanged.
-- source:
--   New explicit witness independently generated for the P07 rank-spectrum study; background research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Definitions.hex_78.hex_73.Def_P07Effective8Rank40

theorem P07EffectiveEightRankForty :
  (∀ i j : Fin 256, P07FullWitness40.multiplicationMatrix i j =
      (if Nat.land j.val 15 = 0 ∧ Nat.lor j.val 15 = i.val then 1 else 0) +
      (if Nat.land j.val 114 = 0 ∧ Nat.lor j.val 114 = i.val then 1 else 0) +
      (if Nat.land j.val 156 = 0 ∧ Nat.lor j.val 156 = i.val then 1 else 0) +
      (if Nat.land j.val 169 = 0 ∧ Nat.lor j.val 169 = i.val then 1 else 0) +
      (if Nat.land j.val 228 = 0 ∧ Nat.lor j.val 228 = i.val then 1 else 0)) ∧
  P07FullWitness40.multiplicationMatrix.rank = 40 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses40.witness40ContractionLinear) = 8 := by sorry
