-- Prove2me | Theorems.hex_d4.hex_8b.Thm_PerishableInventory_fixed_block_guarantee
-- name    : PerishableInventory.fixed_block_guarantee
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T02:12:15.168941+00:00
-- url     : https://prove2.me/theorems/d48b4e67-9261-50a0-bf06-300d7896645b
-- title:
--   Eq. (6) (a guarantee from blocks of fixed length)
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), fix a block length $L\ge m$, let $k=L-m+1$ be the number of complete lifetime windows in a block, and define the block objective
--
--   $$C_L^{\rm blk}(s)=g(s)+\frac wk\,\mathbb E P_L(s),\qquad 0\le s\le z^*,$$
--
--   where $g(s)=h\,\mathbb E(s-D)^++p\,\mathbb E(D-s)^+$, $P_L(s)$ is the largest total surplus of disjoint complete lifetime windows in $L$ periods under the constant target $s$, and $z^*$ is the newsvendor target. Let $C(s)$ be the long-run average cost of the base stock $s$, $B=g(z^*)$ the newsvendor cost and $C^*$ the unrestricted optimum. Then:
--
--   1. $C_L^{\rm blk}$ bounds the operating cost: $C(s)\le C_L^{\rm blk}(s)$ for every $s\in[0,z^*]$;
--   2. the minimum of the block objective satisfies eq. (6),
--   $$\min_{0\le s\le z^*}{C_L^{\rm blk}}(s)-B\le\frac{C^*-B}{1-\exp(-k/L)};$$
--   3. a minimizer $s_0$ of $C_L^{\rm blk}$ over $[0,z^*]$ is a base stock with the same bound on its operating cost:
--   $$C(s_0)-B\le\frac{C^*-B}{1-\exp(-k/L)}.$$
--
--   This calculation replaces the simulation of Proposition 2 with an exact expectation over a block of $L$ demands, and the factor $1/(1-\exp(-k/L))$ decreases to $e/(e-1)$ as $L$ grows.
--
--   **Formalization Note** $C_L^{\rm blk}$ is `blockObjective S m L h p w` in `perishable_inventory_calibration`, with $\mathbb E P_L(s)$ computed from the demands of a demand environment `S`; its value does not depend on the environment. The minimum is written as the infimum of $C_L^{\rm blk}$ over $[0,z^*]$, and the bounds (6) are stated in the equivalent multiplied form $(1-e^{-k/L})(\,\cdot\,-B)\le C^*-B$ in $[0,\infty]$, where differences are truncated at $0$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
--
--   In the current version of the paper, the block objective is eq. (8) and the block bound is eq. (9), with $1-x_L$ in place of $1-\exp(-k/L)$, where $x_L\in(0,1)$ solves $e(1-x)x^{x/(1-x)}=k/L$; see the item `fixed_block_guarantee_root`. This item keeps the bound of an earlier version.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.1, eqs. (8) and (9), p. 12, of which this is the earlier form with 1 - exp(-k/L) in place of 1 - x_L.

import Mathlib
import Definitions.hex_72.hex_da.Def_perishable_inventory_calibration

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem fixed_block_guarantee (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w)
    (S : DemandEnv μ) (L : ℕ) (hL : m ≤ L) :
    (∀ s ∈ Set.Icc 0 (nvTarget μ h p),
        avgCost S m h p w (fun _ _ => s) ≤ ENNReal.ofReal (blockObjective S m L h p w s)) ∧
      ENNReal.ofReal (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
          ENNReal.ofReal
            (sInf (blockObjective S m L h p w '' Set.Icc 0 (nvTarget μ h p)) - nvCost μ h p)
        ≤ optCost μ m h p w - ENNReal.ofReal (nvCost μ h p) ∧
      ∀ s₀ ∈ Set.Icc 0 (nvTarget μ h p),
        (∀ s ∈ Set.Icc 0 (nvTarget μ h p),
          blockObjective S m L h p w s₀ ≤ blockObjective S m L h p w s) →
        ENNReal.ofReal (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
            (avgCost S m h p w (fun _ _ => s₀) - ENNReal.ofReal (nvCost μ h p))
          ≤ optCost μ m h p w - ENNReal.ofReal (nvCost μ h p) := by sorry

end PerishableInventory
