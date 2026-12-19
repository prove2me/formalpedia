-- Prove2me | Theorems.hex_a4.hex_fb.Thm_AutobidInapprox_poa_multiplier_spread_capped_surplus_tight
-- name    : AutobidInapprox.poa_multiplier_spread_capped_surplus_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:17:13.256298+00:00
-- url     : https://prove2.me/theorems/a4fb1948-3e8c-5b19-8270-0526c823d992
-- title:
--   Tightness of the capped-surplus multiplier spread bounds ($\kappa\,\mathrm{OPT}=(2\kappa-1)\mathrm{Wel}$, $\mathrm{cs}=0$)
-- statement:
--   This result shows that the two capped-surplus bounds with parameter $\kappa$ are tight:
--
--   $$
--   \kappa\,\mathrm{OPT}+(\kappa-1)\,\mathrm{cs}\le(2\kappa-1)\,\mathrm{Wel},\qquad \kappa\,\mathrm{OPT}\le(2\kappa-1)\,\mathrm{Rev}+\kappa\,\mathrm{cs}.
--   $$
--
--   Here $\mathrm{cs}$ is the surplus of the autobidders at the cap.
--
--   **Claim.** Let $M$ be a cap and $\kappa\in[1,M]$. There is a valid instance without reserve prices, with two autobidders and two items, in which the multipliers satisfy $m_i\le\kappa\,m_{i'}$. It has an autobidding equilibrium with
--
--   $$
--   \mathrm{Wel}=\mathrm{Rev}=1,\qquad\mathrm{cs}=0,\qquad\mathrm{OPT}=2-\tfrac1{\kappa},
--   $$
--
--   so both bounds hold with equality.
--
--   In the witness, autobidder 1 has values $(1/\kappa,\,1-1/\kappa)$, autobidder 2 has values $(1,0)$, the multipliers are $m=(\kappa,1)$, and autobidder 1 wins both items, paying exactly its value.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The capped-surplus multiplier spread bounds are tight** (Definition 2.1, Items 4-5, p. 8, and
Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). For every cap
`M` and every `κ ∈ [1, M]` there is a valid no-reserve instance with two autobidders and two items,
satisfying the multiplier spread condition with parameter `κ`, and an autobidding equilibrium of welfare and
revenue `1`, zero surplus `cs` for the autobidders at the cap, and optimal welfare `2 - 1/κ`. Hence
both `κ · OPT + (κ - 1) · cs ≤ (2κ - 1) · Wel` and `κ · OPT ≤ (2κ - 1) · Rev + κ · cs` hold with
equality. -/
theorem poa_multiplier_spread_capped_surplus_tight (M κ : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧ (∀ i i', m i ≤ κ * m i') ∧
      I.welfare x = 1 ∧ I.revenue m x = 1 ∧ I.optAllocWelfare = 2 - 1 / κ ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 ∧
      κ * I.optAllocWelfare + (κ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = (2 * κ - 1) * I.welfare x ∧
      κ * I.optAllocWelfare = (2 * κ - 1) * I.revenue m x + κ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
