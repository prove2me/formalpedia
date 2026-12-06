-- Prove2me | Theorems.hex_86.hex_e8.Thm_P07NormalizedPairingRankElevenToTen
-- name    : P07NormalizedPairingRankElevenToTen
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T17:59:47.860996+00:00
-- url     : https://prove2.me/theorems/86e89761-f9de-5da4-bab4-b7d955b5ae23
-- title:
--   A normalized P07 pairing matrix cannot have rank eleven
-- statement:
--   Let $g$ be a four-form coefficient function over $\mathbb F_2$ in the displayed P07 normal form: $g_{0123}=g_{0145}=1$ and every coefficient supported on three of $\{0,1,2,3\}$ and one outside is zero. If the pair-indexed pairing matrix $W(g)$ has rank at most $11$, then its rank is at most $10$. In particular, rank $11$ is excluded in this normal form. This theorem does not alone establish the complete multiplication-rank spectrum.
-- source:
--   Strengthening of the public P07 normalized rank-ten analysis https://prove2.me/theorems/c060ee40-a3d2-5636-a3fe-8a36de85a051; background https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl.

import Definitions.hex_fc.hex_5d.Def_P07MixedGrid

theorem P07NormalizedPairingRankElevenToTen (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0,1,2,3} = 1) (hAB : g {0,1,4,5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0,1,2,3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (P07FourForm.pairing g).rank ≤ 11) :
    (P07FourForm.pairing g).rank ≤ 10 := by sorry
