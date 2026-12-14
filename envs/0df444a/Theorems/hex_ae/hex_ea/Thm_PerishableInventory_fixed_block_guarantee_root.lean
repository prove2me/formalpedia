-- Prove2me | Theorems.hex_ae.hex_ea.Thm_PerishableInventory_fixed_block_guarantee_root
-- name    : PerishableInventory.fixed_block_guarantee_root
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T00:43:46.06862+00:00
-- url     : https://prove2.me/theorems/aeea97e3-8e05-57d2-ab33-0940b418caad
-- title:
--   Eq. (8) (a guarantee from blocks of fixed length, with $\psi(x_L)=k/L$)
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), fix a block length $L\ge m$, let $k=L-m+1$, and define the block objective
--
--   $$C_L^{\rm blk}(s)=g(s)+\frac wk\,\mathbb E P_L(s),\qquad 0\le s\le z^*,$$
--
--   of eq. (8), where $g(s)=h\,\mathbb E(s-D)^++p\,\mathbb E(D-s)^+$, $P_L(s)$ is the largest total surplus of disjoint complete lifetime windows in $L$ periods under the constant target $s$, and $z^*$ is the newsvendor target. Let $x_L$ be the solution in $(0,1)$ of $\psi(x_L)=k/L$, with $\psi(x)=e(1-x)x^{x/(1-x)}$ from eq. (4). If $s_L^{\rm blk}$ minimizes $C_L^{\rm blk}$ over $[0,z^*]$, then
--
--   $$C(s_L^{\rm blk})-B\le C_L^{\rm blk}(s_L^{\rm blk})-B\le\frac{C^*-B}{1-x_L},$$
--
--   where $C(s)$ is the long-run average cost of the base stock $s$, $B$ the newsvendor cost and $C^*$ the unrestricted optimum. This is eq. (9). For a three-day item and a twelve-day block, $k/L=10/12$ and the factor $1/(1-x_L)$ is less than $1.736$; as $L$ grows, $k/L$ tends to one and the factor decreases to $\gamma_\star$. The block bound of an earlier version of the paper, with $1-\exp(-k/L)$ in place of $1-x_L$, is the item `fixed_block_guarantee`.
--
--   **Formalization Note** $C_L^{\rm blk}$ is `blockObjective S m L h p w` in `perishable_inventory_calibration`, with $\mathbb E P_L(s)$ computed from the demands of a demand environment `S`; its value does not depend on the environment. The second bound is stated in the multiplied form $(1-x_L)(C_L^{\rm blk}(s_L^{\rm blk})-B)\le C^*-B$, and differences in $[0,\infty]$ are truncated at $0$. The root $x_L$ is passed as a real $x$ with $0<x<1$ and $e(1-x)x^{x/(1-x)}=k/L$; by `fixed_root_facts` exactly one such $x$ exists. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.1, "A calculation using blocks of a fixed length", eqs. (8) and (9), p. 12; proof in Online Appendix B.1, pp. ec9-ec13.

import Mathlib
import Definitions.hex_72.hex_da.Def_perishable_inventory_calibration

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem fixed_block_guarantee_root (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) (L : ℕ) (hL : m ≤ L)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = ((L - m + 1 : ℕ) : ℝ) / L)
    (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Icc 0 (nvTarget μ h p))
    (hmin : ∀ s ∈ Set.Icc 0 (nvTarget μ h p),
      blockObjective S m L h p w s₀ ≤ blockObjective S m L h p w s) :
    avgCost S m h p w (fun _ _ => s₀) - ENNReal.ofReal (nvCost μ h p)
        ≤ ENNReal.ofReal (blockObjective S m L h p w s₀ - nvCost μ h p) ∧
      ENNReal.ofReal (1 - x) * ENNReal.ofReal (blockObjective S m L h p w s₀ - nvCost μ h p)
        ≤ optCost μ m h p w - ENNReal.ofReal (nvCost μ h p) := by sorry

end PerishableInventory
