-- Prove2me | Theorems.hex_ad.hex_9b.Thm_P07EffectiveEightQuarticRankSpectrumInclusion
-- name    : P07EffectiveEightQuarticRankSpectrumInclusion
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T18:43:11.917733+00:00
-- url     : https://prove2.me/theorems/ad9b298d-b0e3-5f9b-9602-ac8a53a7d600
-- title:
--   Only nine even multiplication ranks are possible for effective eight-variable quartics
-- statement:
--   For an eight-variable homogeneous squarefree quartic over $\mathbb F_2$ whose complementary four-form has contraction rank eight, the square-zero multiplication rank must be one of $30,32,34,36,38,40,42,44,46$. This theorem proves that other ranks are impossible; it does not by itself assert that all nine ranks are attained.
-- source:
--   Lower bound https://prove2.me/theorems/4b3e25c5-3731-5a9a-98cd-21f94f90ce09; rank identity https://prove2.me/theorems/eb1488b8-df1c-5f3f-8445-df250a1ba54c; upper bound https://prove2.me/theorems/182b05bf-376b-5c6a-9813-3b037aad727d; original event https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl.

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
import Definitions.hex_53.hex_ba.Def_P07QuarticMultiplication

theorem P07EffectiveEightQuarticRankSpectrumInclusion (f : Finset (Fin 8) → ZMod 2)
    (heff : Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8) :
    (P07GlobalUpper.multiplication f).rank = 30 ∨
    (P07GlobalUpper.multiplication f).rank = 32 ∨
    (P07GlobalUpper.multiplication f).rank = 34 ∨
    (P07GlobalUpper.multiplication f).rank = 36 ∨
    (P07GlobalUpper.multiplication f).rank = 38 ∨
    (P07GlobalUpper.multiplication f).rank = 40 ∨
    (P07GlobalUpper.multiplication f).rank = 42 ∨
    (P07GlobalUpper.multiplication f).rank = 44 ∨
    (P07GlobalUpper.multiplication f).rank = 46 := by sorry
