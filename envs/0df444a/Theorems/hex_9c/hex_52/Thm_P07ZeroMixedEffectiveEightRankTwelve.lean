-- Prove2me | Theorems.hex_9c.hex_52.Thm_P07ZeroMixedEffectiveEightRankTwelve
-- name    : P07ZeroMixedEffectiveEightRankTwelve
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T15:29:15.869253+00:00
-- url     : https://prove2.me/theorems/9c526516-a638-535e-b65b-d6b590cc9bd2
-- title:
--   Pairing rank at least twelve in the zero mixed-block case
-- statement:
--   Let $g$ be a four-form over $\mathbb F_2$ on variables $0,\ldots,7$, and write $A=\{0,1,2,3\}$. Let $W$ be the matrix indexed by two-element subsets, with $W_{I,J}=g_{I\cup J}$ when $I$ and $J$ are disjoint and $0$ otherwise. Suppose $g_{0123}=1$, all coefficients involving exactly three variables from $A$ are zero, and all coefficients involving exactly two variables from $A$ are zero. If the contraction map $v\mapsto\iota_v g$ has rank $8$, then $\operatorname{rank}(W)\geq12$.
--
--   The result covers the zero $(2,2)$ block in the specified four-plus-four normal form. It does not establish the complete multiplication-rank spectrum or the general Extended Frege lower bound.
-- source:
--   P07 research event P07:v3:20261205T102030Z:01, zero (2,2) normal-form case; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T102030Z.jsonl

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10

theorem P07ZeroMixedEffectiveEightRankTwelve (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 → g s = 0)
    (heff : Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8) :
    12 ≤ (P07FourForm.pairing g).rank := by sorry
