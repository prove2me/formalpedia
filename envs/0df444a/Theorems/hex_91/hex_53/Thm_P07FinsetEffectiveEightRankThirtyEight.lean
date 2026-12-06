-- Prove2me | Theorems.hex_91.hex_53.Thm_P07FinsetEffectiveEightRankThirtyEight
-- name    : P07FinsetEffectiveEightRankThirtyEight
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T19:26:18.671844+00:00
-- url     : https://prove2.me/theorems/915366e8-442c-533b-8369-ea35fe80d654
-- title:
--   An effective eight-variable quartic of multiplication rank 38 in the finite-set model
-- statement:
--   There exists a homogeneous squarefree quartic in the eight-variable square-zero algebra over $\mathbb F_2$ whose complementary four-form has contraction rank $8$ and whose multiplication map has rank $38$. This states attainability in the same finite-set model used for the general rank bound and formula.
-- source:
--   Explicit effective-eight rank-38 witness, P07 research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl; multiplication-rank formula https://prove2.me/theorems/eb1488b8-df1c-5f3f-8445-df250a1ba54c

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
import Definitions.hex_53.hex_ba.Def_P07QuarticMultiplication

theorem P07FinsetEffectiveEightRankThirtyEight : ∃ f : Finset (Fin 8) → ZMod 2,
    Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8 ∧
    (P07GlobalUpper.multiplication f).rank = 38 := by sorry
