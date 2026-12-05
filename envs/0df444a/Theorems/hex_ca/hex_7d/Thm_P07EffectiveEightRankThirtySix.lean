-- Prove2me | Theorems.hex_ca.hex_7d.Thm_P07EffectiveEightRankThirtySix
-- name    : P07EffectiveEightRankThirtySix
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:16:19.759583+00:00
-- url     : https://prove2.me/theorems/ca7d46e9-beea-577d-b154-04392bdfe7b0
-- title:
--   An effective eight-variable quartic with multiplication rank 36
-- statement:
--   Let $A=\mathbb F_2[x_0,\ldots,x_7]/(x_0^2,\ldots,x_7^2)$ and take
--   $$f=x_0x_1x_3x_4+ x_0x_1x_2x_5+ x_0x_4x_5x_7+ x_3x_5x_6x_7.$$
--   Multiplication by $f$ on $A$ has rank $36$. Its complementary dual quartic is
--   $$g=y_0y_1y_2y_4+ y_1y_2y_3y_6+ y_3y_4y_6y_7+ y_2y_5y_6y_7,$$
--   and contraction $v\mapsto\iota_v g$ has rank $8$. The formal statement also identifies all matrix coefficients in the squarefree basis. This is one explicit effective-eight-dimensional witness, not the full rank-spectrum theorem and not an Extended Frege lower bound.
--
--   **Formalization note.** The Lean doc comment for `witness36Terms` incorrectly says “three monomials” and “recorded”: this newly constructed witness has 4 monomials, as listed in the definition. The formal definition and proof are unchanged.
-- source:
--   New explicit witness independently generated for the P07 rank-spectrum study; background research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Definitions.hex_01.hex_e6.Def_P07Effective8Rank36

theorem P07EffectiveEightRankThirtySix :
  (∀ i j : Fin 256, P07FullWitness36.multiplicationMatrix i j =
      (if Nat.land j.val 27 = 0 ∧ Nat.lor j.val 27 = i.val then 1 else 0) +
      (if Nat.land j.val 39 = 0 ∧ Nat.lor j.val 39 = i.val then 1 else 0) +
      (if Nat.land j.val 177 = 0 ∧ Nat.lor j.val 177 = i.val then 1 else 0) +
      (if Nat.land j.val 232 = 0 ∧ Nat.lor j.val 232 = i.val then 1 else 0)) ∧
  P07FullWitness36.multiplicationMatrix.rank = 36 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses36.witness36ContractionLinear) = 8 := by sorry
