-- Prove2me | Theorems.hex_ce.hex_6d.Thm_P07EffectiveEightPairingRankAtLeastEleven
-- name    : P07EffectiveEightPairingRankAtLeastEleven
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T17:50:07.828946+00:00
-- url     : https://prove2.me/theorems/ce6d4af3-9db6-577a-826a-5b33c2073f20
-- title:
--   Every effective eight-variable four-form has pairing rank at least eleven
-- statement:
--   For every four-form coefficient function $g$ over $\mathbb F_2$ on eight variables whose contraction map has rank eight, the pair-indexed pairing matrix $W(g)$ has rank at least $11$. No anchor, mixed-block or normal-form assumption remains in the statement. This result excludes pairing rank at most ten; it does not by itself establish the full multiplication-rank spectrum.
-- source:
--   P07 event https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl and the public P07 normal-form, normalization, and permutation theorems.

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10

theorem P07EffectiveEightPairingRankAtLeastEleven
    (g : Finset (Fin 8) → ZMod 2)
    (heff : Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8) :
    11 ≤ (P07FourForm.pairing g).rank := by sorry
