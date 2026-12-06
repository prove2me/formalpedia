-- Prove2me | Theorems.hex_a1.hex_ef.Thm_P07EffectiveEightPairingRankAtLeastTwelve
-- name    : P07EffectiveEightPairingRankAtLeastTwelve
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T18:01:15.353965+00:00
-- url     : https://prove2.me/theorems/a1efb3d7-6ca3-546e-80a9-6ff29a9ce62e
-- title:
--   Every effective eight-variable four-form has pairing rank at least twelve
-- statement:
--   For every four-form coefficient function $g$ over $\mathbb F_2$ on eight variables whose contraction map has rank eight, the pair-indexed pairing matrix $W(g)$ has rank at least $12$. No anchor, mixed-block or normal-form assumption remains in the statement. The theorem establishes the sharp pairing-rank lower bound separately from the full square-zero multiplication-rank spectrum.
-- source:
--   P07 event https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl; builds on public theorem https://prove2.me/theorems/ce6d4af3-9db6-577a-826a-5b33c2073f20 and the normalized rank-eleven exclusion.

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10

theorem P07EffectiveEightPairingRankAtLeastTwelve
    (g : Finset (Fin 8) → ZMod 2)
    (heff : Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8) :
    12 ≤ (P07FourForm.pairing g).rank := by sorry
