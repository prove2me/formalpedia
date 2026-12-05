-- Prove2me | Theorems.hex_c0.hex_60.Thm_P07GeneralNormalizedRankTenNotEffectiveEight
-- name    : P07GeneralNormalizedRankTenNotEffectiveEight
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:07:39.064177+00:00
-- url     : https://prove2.me/theorems/c060ee40-a3d2-5636-a3fe-8a36de85a051
-- title:
--   A normalized eight-variable four-form of pairing rank at most ten is not effective in eight variables
-- statement:
--   Let $g$ be a four-form over $\mathbb F_2$ on variables $0,\ldots,7$, let $A=\{0,1,2,3\}$, and let $W$ be its pairing matrix on two-element subsets: $W_{I,J}=g_{I\cup J}$ for disjoint $I,J$ and $0$ otherwise. Assume $g_{0123}=g_{0145}=1$, every coefficient involving exactly three variables from $A$ is zero, and $\operatorname{rank}(W)\leq 10$. Then the contraction map $v\mapsto\iota_v g$ has rank different from $8$.
--
--   There is no restriction to a single nonzero $(2,2)$ coefficient: the mixed block is otherwise arbitrary. The conclusion is conditional on the displayed normal form and does not by itself establish the full multiplication-rank spectrum.
-- source:
--   P07 research event P07:v3:20261205T103030Z:01, rank-ten mixed-block factorization; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl

import Definitions.hex_fc.hex_5d.Def_P07MixedGrid

theorem P07GeneralNormalizedRankTenNotEffectiveEight (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (P07FourForm.pairing g).rank ≤ 10) :
    Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) ≠ 8 := by sorry
