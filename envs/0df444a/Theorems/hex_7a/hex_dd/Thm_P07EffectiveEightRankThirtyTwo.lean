-- Prove2me | Theorems.hex_7a.hex_dd.Thm_P07EffectiveEightRankThirtyTwo
-- name    : P07EffectiveEightRankThirtyTwo
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:13:08.435357+00:00
-- url     : https://prove2.me/theorems/7add4fbf-29a3-5b83-8b9a-168dc4f1e5e8
-- title:
--   An effective eight-variable quartic with multiplication rank 32
-- statement:
--   Let $A=\mathbb F_2[x_0,\ldots,x_7]/(x_0^2,\ldots,x_7^2)$ and take
--   $$f=x_2x_3x_4x_5+x_2x_3x_6x_7+x_4x_5x_6x_7.$$
--   Multiplication by $f$ on $A$ has rank $32$. Its complementary dual quartic is
--   $$g=y_0y_1y_2y_3+y_0y_1y_4y_5+y_0y_1y_6y_7,$$
--   and contraction $v\mapsto\iota_v g$ has rank $8$. The formal statement also identifies all matrix coefficients in the squarefree basis. This is one explicit effective-eight-dimensional witness, not the full rank-spectrum theorem and not an Extended Frege lower bound.
-- source:
--   P07 research event P07:v3:20261205T101030Z:01, explicit rank-32 witness; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Definitions.hex_8e.hex_49.Def_P07Effective8Rank32

theorem P07EffectiveEightRankThirtyTwo :
  (∀ i j : Fin 256, P07FullWitness32.multiplicationMatrix i j =
    (if Nat.land j.val 60 = 0 ∧ Nat.lor j.val 60 = i.val then 1 else 0) +
    (if Nat.land j.val 204 = 0 ∧ Nat.lor j.val 204 = i.val then 1 else 0) +
    (if Nat.land j.val 240 = 0 ∧ Nat.lor j.val 240 = i.val then 1 else 0)) ∧
  P07FullWitness32.multiplicationMatrix.rank = 32 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses32.witness32ContractionLinear) = 8 := by sorry
