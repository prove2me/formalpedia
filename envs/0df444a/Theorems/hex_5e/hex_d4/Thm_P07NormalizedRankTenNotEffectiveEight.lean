-- Prove2me | Theorems.hex_5e.hex_d4.Thm_P07NormalizedRankTenNotEffectiveEight
-- name    : P07NormalizedRankTenNotEffectiveEight
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T15:12:15.758363+00:00
-- url     : https://prove2.me/theorems/5ed4d4cc-44a5-5feb-989e-561240aebd75
-- title:
--   A rank-ten normal form forces degeneracy of an eight-variable four-form
-- statement:
--   Let $g$ be a four-form over $\mathbb F_2$ on the variables $0,\ldots,7$, and put $A=\{0,1,2,3\}$. Let $W$ be the matrix indexed by two-element subsets, with $W_{I,J}=g_{I\cup J}$ when $I$ and $J$ are disjoint and $0$ otherwise. Suppose that $g_{0123}=g_{0145}=1$, that every coefficient involving exactly three variables from $A$ is zero, and that the only nonzero coefficient involving exactly two variables from $A$ is $g_{0145}$. If $\operatorname{rank}(W)\leq 10$, then the contraction map $v\mapsto\iota_v g$ does not have rank $8$.
--
--   This proves a specified normalized subcase of the proposed P07 rank gap. It does not prove that every effective-eight-dimensional four-form can be put into this normal form, or establish the complete multiplication-rank spectrum.
-- source:
--   P07 research event P07:v3:20261205T103030Z:01, normalized simple (2,2) rank-ten subcase; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10

theorem P07NormalizedRankTenNotEffectiveEight (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (h2 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 →
      s ≠ {0, 1, 4, 5} → g s = 0)
    (hrank : (P07FourForm.pairing g).rank ≤ 10) :
    Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) ≠ 8 := by sorry
