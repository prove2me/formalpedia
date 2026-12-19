-- Prove2me | Theorems.hex_a3.hex_d3.Thm_AutobidInapprox_poa_capped_surplus
-- name    : AutobidInapprox.poa_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:39:01.67505+00:00
-- url     : https://prove2.me/theorems/a3d3864f-66c1-563d-a2c3-e0f3921c87d3
-- title:
--   PoA slack is the capped autobidders' surplus: $\mathrm{OPT}+\sum_{m_i=M}\mathrm{sur}_i\le2\,\mathrm{Wel}$
-- statement:
--   This result identifies the slack in the price-of-anarchy bound of Proposition 2.6 as the surplus of the autobidders whose multipliers sit at the cap.
--
--   Consider an instance without reserve prices, with multiplier cap $M$, a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1), and let $p_{ij}$ be the price paid by $i$ for item $j$. For each autobidder, define the surplus
--
--   $$
--   \mathrm{sur}_i=\sum_{j\in S}x_{ij}\,(v_{ij}-p_{ij}),
--   $$
--
--   which is nonnegative by the RoS constraint. Let $C=\{i: m_i=M\}$ be the set of capped autobidders. Then
--
--   1. the welfare exceeds the revenue exactly by the capped autobidders' surplus:
--   $$
--   \mathrm{Wel}(x)-\mathrm{Rev}(m,x)=\sum_{i\in C}\mathrm{sur}_i;
--   $$
--   2. consequently,
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)+\sum_{i\in C}\mathrm{sur}_i\;\le\;2\,\mathrm{Wel}(x).
--   $$
--
--   The first identity holds because Item 5 of Definition 2.1 (maximal pacing) makes the RoS constraint bind for every uncapped autobidder. The second statement sharpens $\mathrm{OPT}\le2\,\mathrm{Wel}(x)$: an equilibrium can approach the factor $2$ only if the capped autobidders extract almost no surplus.
--
--   **Formalization Note** The capped set is encoded by the indicator `if m i = I.M`, and $p_{ij}$ is `price m i j`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Item 5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The price-of-anarchy slack is the surplus of the capped autobidders** (Definition 2.1,
Item 5 (maximal pacing), p. 8, and Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). In an autobidding equilibrium `(m, x)` of a no-reserve instance with
nonnegative values:
1. the welfare exceeds the revenue exactly by the total surplus `Σ_j x_{ij} (v_{ij} - p_{ij})` of the
   autobidders at the cap `m_i = M` (every other autobidder's RoS constraint binds);
2. consequently `sup_{x*} Wel(x*) + Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - p_{ij}) ≤ 2 Wel(x)`. -/
theorem poa_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.welfare x - I.revenue m x =
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ∧
    I.optAllocWelfare +
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      2 * I.welfare x := by
  sorry

end AutobidInapprox
