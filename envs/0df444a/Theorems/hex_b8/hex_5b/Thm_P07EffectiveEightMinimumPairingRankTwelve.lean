-- Prove2me | Theorems.hex_b8.hex_5b.Thm_P07EffectiveEightMinimumPairingRankTwelve
-- name    : P07EffectiveEightMinimumPairingRankTwelve
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T18:06:24.042478+00:00
-- url     : https://prove2.me/theorems/b85b6e9b-c91f-59d5-9d96-041e78deaa8a
-- title:
--   The minimum pairing rank of an effective eight-variable four-form is twelve
-- statement:
--   Among four-forms over $\mathbb F_2$ on eight variables whose contraction map has rank eight, the minimum rank of the pair-indexed pairing matrix is exactly $12$. The lower bound holds for every such four-form; an explicit three-term four-form attains it. This is a theorem about the pairing matrix and does not by itself establish the full square-zero multiplication-rank spectrum.
-- source:
--   Universal lower bound https://prove2.me/theorems/a1efb3d7-6ca3-546e-80a9-6ff29a9ce62e and explicit quartic witness https://prove2.me/theorems/b9ded4cd-d3a2-5110-9a84-b7ca23a2f291; P07 research event https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl.

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10

theorem P07EffectiveEightMinimumPairingRankTwelve :
    (∀ g : Finset (Fin 8) → ZMod 2,
      Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8 →
      12 ≤ (P07FourForm.pairing g).rank) ∧
    (∃ g : Finset (Fin 8) → ZMod 2,
      Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8 ∧
      (P07FourForm.pairing g).rank = 12) := by sorry
