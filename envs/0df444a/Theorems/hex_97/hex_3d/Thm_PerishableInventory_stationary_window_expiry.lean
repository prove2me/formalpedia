-- Prove2me | Theorems.hex_97.hex_3d.Thm_PerishableInventory_stationary_window_expiry
-- name    : PerishableInventory.stationary_window_expiry
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T18:49:44.260877+00:00
-- url     : https://prove2.me/theorems/973d797b-2492-5905-9b5d-9cad6d3d170a
-- title:
--   FIFO window bound for a stationary policy: stock minus demand over one shelf life is at most the expiry
-- statement:
--   Consider a stationary admissible policy with shelf life $m\ge1$, a period $t$ and a sample path on which the demands $D_t,\dots,D_{t+m-1}$ are nonnegative. Then the expiry $E_t$ is nonnegative, and
--
--   $$Y_t-\sum_{j=0}^{m-1}D_{t+j}\ \le\ \sum_{j=0}^{m-1}E_{t+j},$$
--
--   where $Y_t$ is the available stock after ordering in period $t$. Under FIFO issuing, the $Y_t$ units on hand in period $t$ are the oldest units in every later period, so they are sold first, each of them sells or expires within the periods $t,\dots,t+m-1$, and at most $D_t+\cdots+D_{t+m-1}$ of them sell. This is the first step of the proof of Proposition 1 in the source paper ("at least $y_i-Z_i$ expire there"), stated for the two-sided dynamics of a stationary policy; the proof of Lemma B.1 uses it in the form "at most $Z_i$ of the $Y_i$ units can sell".
--
--   **Formalization Note** The policy is a `StationaryPolicy μ m`; $Y_t$ is `π.stock t`, $E_t$ is `π.expiryAt t`, and periods are integers. Bucket contents are nonnegative because every period's stock is produced by the FIFO dynamics from the previous period.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Online Appendix A.2, proof of Proposition 1, Step 1, pp. ec1-ec2; used in Online Appendix B.1, proof of Lemma B.1, Step 2, p. ec7.

import Mathlib
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem stationary_window_expiry (μ : Measure ℝ) (m : ℕ) (hm : 1 ≤ m)
    (π : StationaryPolicy μ m) (t : ℤ) (ω : π.Ω) (hd : ∀ j < m, 0 ≤ π.D (t + j) ω) :
    0 ≤ π.expiryAt t ω ∧
      π.stock t ω - ∑ j ∈ Finset.range m, π.D (t + j) ω
        ≤ ∑ j ∈ Finset.range m, π.expiryAt (t + j) ω := by sorry

end PerishableInventory
