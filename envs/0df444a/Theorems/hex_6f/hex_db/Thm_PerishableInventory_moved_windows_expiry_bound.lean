-- Prove2me | Theorems.hex_6f.hex_db.Thm_PerishableInventory_moved_windows_expiry_bound
-- name    : PerishableInventory.moved_windows_expiry_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T18:52:00.407858+00:00
-- url     : https://prove2.me/theorems/6fdb28e9-9890-55aa-948a-a0c627219e98
-- title:
--   Theorem 2, Step 2: $W(s)\le\lambda_m\mathbb E(s-Z)^++\frac{(1-\lambda_m)\rho^{m-1}}{m}\mathbb E(s-D)^+$
-- statement:
--   Let the daily demands be i.i.d. with law $\mu$, nonnegative and with finite mean, let $m\ge1$, $h>0$, $p>0$, $\rho=p/(p+h)$, $\lambda_m=(1-\rho)/(1-\rho^m)$ and $Z=D_0+\cdots+D_{m-1}$. For a fixed target $0\le s\le z^*$, the long-run mean expiry $W(s)=\lim_n\mathbb E P_n(s)/n$ satisfies
--
--   $$W(s)\le\lambda_m\,\mathbb E(s-Z)^++\frac{(1-\lambda_m)\rho^{m-1}}{m}\,\mathbb E(s-D)^+ .$$
--
--   This is Step 2 of the proof of Theorem 2 in the source paper. Within each run of low dates, group the possible starts of all-low windows into blocks of $m$ consecutive starts counted from the end; disjoint windows use at most one start per block, whose contribution is at most the surplus at the block's last start plus the positive differences $\sum(H_i-H_{i+1})^+$, where $H_i=(s-Z_i)^+$. A date contributes such a difference with probability $(1-\lambda_m)\rho^m$, and by exchangeability of the low demands, moving a window back one day gains at most $\mathbb E(s-D)^+/(m\rho)$ in expectation.
--
--   **Formalization Note** $W(s)$ is passed as a real `W` with the limit hypothesis, as in `base_stock_average_cost`; $\mathbb E(s-Z)^+$ is computed from the demands of a demand environment `S` and $\mathbb E(s-D)^+$ from $\mu$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and $h>0$, $p>0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Online Appendix B.3, proof of Theorem 2, Step 2, pp. ec15-ec17.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem moved_windows_expiry_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s)
    (hsz : s ≤ nvTarget μ h p) (W : ℝ)
    (hW : Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n)
      atTop (nhds W)) :
    W ≤ (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) *
          ∫ ω, max 0 (s - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P +
        (1 - (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m)) * (p / (p + h)) ^ (m - 1) / m *
          ∫ y, max 0 (s - y) ∂μ := by sorry

end PerishableInventory
