-- Prove2me | Theorems.hex_5c.hex_c8.Thm_PerishableInventory_time_average_expiry_charge
-- name    : PerishableInventory.time_average_expiry_charge
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T18:51:09.405344+00:00
-- url     : https://prove2.me/theorems/5cc846dd-b172-5277-8743-69ef7b105dc8
-- title:
--   Lemma 2, time-averaged: the expiry charge of the stock of any admissible policy, averaged over block starts
-- statement:
--   Let the daily demands be i.i.d. with law $\mu$ and nonnegative, let $m\ge1$, $L\ge m$, $k=L-m+1$ and $H_L(u)=\mathbb E P_L(u)/k$, where $P_L(u)$ is the largest total surplus of disjoint complete lifetime windows in the first $L$ periods at the constant target $u$. Take any admissible policy on any demand environment (no stationarity is assumed), starting from an empty store, with stock after ordering $Y_t$ and expiry $E_t$ in period $t$. Then for $0\le s\le r$ and every $n\ge0$,
--
--   $$H_L(s)\sum_{u<n}\mathbb P(Y_u\ge r)+H'_{L,+}(s)\sum_{u<n}\mathbb E\min\{(Y_u-s)^+,r-s\}\le\frac Lk\sum_{u<n+L}\mathbb E\,E_u+L\,H_L(r),$$
--
--   where $H'_{L,+}$ is the right derivative. This is a time-averaged variant of Lemma B.1 (eq. (B.1)) of the source paper for an arbitrary admissible policy: divided by $n$, it is Lemma B.1 for the average of the laws of $Y_0,\dots,Y_{n-1}$, up to an error $LH_L(r)/n$. The proof follows the paper's proof of Lemma B.1 but averages over block starts instead of using stationarity. For each block start $j<n$, the pathwise bound (B.4) holds on the dates $j,\dots,j+L-1$ (the item `reversed_store_joint_charge`, with the FIFO window inequality). The reversed store's expiry and mark on date $j+t$ depend only on $D_{j+t},\dots,D_{j+L-1}$, which are independent of $Y_{j+t}$ and have the same law for every $j$, so the expectations factor as in Step 3 of the proof of Lemma B.1. Summing over $j$, each date is covered at most $L$ times, and the boundary terms cost at most $L\big(H_L(s)+H'_{L,+}(s)(r-s)\big)\le LH_L(r)$ by convexity of $H_L$.
--
--   **Formalization Note** The environment is any `DemandEnv μ` and the policy any `Policy S`; $Y_u$ is `stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) u` and $E_u$ is the corresponding `expiry`. $H_L$ is passed as `H` with its defining equation on the same environment, and $H'_{L,+}(s)$ is `derivWithin H (Set.Ici s) s`. The expected expiries are lower integrals in $[0,\infty]$, since the stock of an arbitrary policy need not be integrable; the left side, a real number, is placed in $[0,\infty]$ by `ENNReal.ofReal`. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand), a standing assumption of Section 3 of the paper; finite mean is not needed here.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Online Appendix B.1, proof of Lemma B.1 (time-averaged variant), Steps 1 to 3, eqs. (B.3) and (B.4), pp. ec6-ec8.

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem time_average_expiry_charge (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) (π : Policy S)
    (L : ℕ) (hL : m ≤ L) (H : ℝ → ℝ)
    (hH : ∀ u : ℝ, H u =
      (∫ ω, packing m L (fun k => S.D k ω) (fun _ => u) ∂S.P) / ((L - m + 1 : ℕ) : ℝ))
    (n : ℕ) (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) :
    ENNReal.ofReal (H s * ∑ u ∈ Finset.range n,
          (S.P {ω | r ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) u}).toReal +
        derivWithin H (Set.Ici s) s * ∑ u ∈ Finset.range n,
          ∫ ω, min (max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) u - s))
            (r - s) ∂S.P)
      ≤ ENNReal.ofReal ((L : ℝ) / ((L - m + 1 : ℕ) : ℝ)) *
          ∑ u ∈ Finset.range (n + L),
            ∫⁻ ω, ENNReal.ofReal (expiry m (fun k => S.D k ω) (fun k => π.y k ω) u) ∂S.P
        + ENNReal.ofReal ((L : ℝ) * H r) := by sorry

end PerishableInventory
