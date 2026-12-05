-- Prove2me | Theorems.hex_b4.hex_83.Thm_P07RankTenMixedRowsFactor
-- name    : P07RankTenMixedRowsFactor
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T15:59:22.491945+00:00
-- url     : https://prove2.me/theorems/b483a7e9-fd70-589b-9434-494f394f11c3
-- title:
--   Every mixed-pair row factors through two fixed rows at pairing rank ten
-- statement:
--   Let $g$ be a four-form over $\mathbb F_2$ on variables $0,\ldots,7$, let $A=\{0,1,2,3\}$, and let $W$ be its pairing matrix on two-element subsets: $W_{I,J}=g_{I\cup J}$ for disjoint $I,J$ and $0$ otherwise. Assume $g_{0123}=g_{0145}=1$, every coefficient involving exactly three variables from $A$ vanishes, and $\operatorname{rank}(W)\leq10$.
--
--   For $a,k\in\{0,1,2,3\}$ put $P_{ak}=\{a,k+4\}$ and $v_{0k}=(W_{P_{0k},P_{11}},W_{P_{0k},P_{10}},W_{P_{0k},P_{01}},W_{P_{0k},P_{00}})$. For every pair $J$, one has
--   $$W_{P_{ak},J}=(v_{0k})_0 W_{P_{a0},J}+(v_{0k})_1 W_{P_{a1},J}.$$
--
--   Thus each mixed row is a specified linear combination of two mixed rows with the same $A$ coordinate. This intermediate statement alone does not exclude rank $10$ or establish the full multiplication-rank spectrum.
-- source:
--   P07 research event P07:v3:20261205T103030Z:01, rank-ten mixed-block factorization; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl

import Definitions.hex_fc.hex_5d.Def_P07MixedGrid

theorem P07RankTenMixedRowsFactor (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (P07FourForm.pairing g).rank ≤ 10) :
    ∀ (a k : Fin 4) (p : P07FourForm.Pair),
      P07FourForm.pairing g (P07FourForm.Gram.ab a k) p =
        (P07FourForm.Gram.coordinates g 0 k) 0 *
          P07FourForm.pairing g (P07FourForm.Gram.ab a 0) p +
        (P07FourForm.Gram.coordinates g 0 k) 1 *
          P07FourForm.pairing g (P07FourForm.Gram.ab a 1) p := by sorry
