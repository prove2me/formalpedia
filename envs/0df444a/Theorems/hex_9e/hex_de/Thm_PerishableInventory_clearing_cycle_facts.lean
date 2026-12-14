-- Prove2me | Theorems.hex_9e.hex_de.Thm_PerishableInventory_clearing_cycle_facts
-- name    : PerishableInventory.clearing_cycle_facts
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:26.67948+00:00
-- url     : https://prove2.me/theorems/9edec112-bea3-5419-8243-04e2a6bb5c6f
-- title:
--   Section 3.2: facts on clearing cycles (probability of a clearing demand, emptying of the store, splitting of the window packing, geometric length, cost of never ordering)
-- statement:
--   Let daily demands $D_1,D_2,\dots$ be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge1$ and the costs $h>0$, $p>0$, $w\ge0$, and suppose the newsvendor target $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ is positive. Call a demand of at least $z^*$ a clearing demand, and let $\alpha=\mathbb P(D\ge z^*)$. Then:
--
--   1. $\alpha\ge h/(p+h)$.
--   2. On any path of demands and for any targets, if the available stock in period $t$ is at most $z^*$ and the demand $d_t$ is at least $z^*$, the store is empty at the start of period $t+1$.
--   3. Let $d_1,d_2,\dots$ be nonnegative demands and $y_1,y_2,\dots$ requests at most $z^*$, and let $P_n$ be the largest total surplus of disjoint complete lifetime windows in periods $1,\dots,n$ (eq. (1)). If $d_j\ge z^*$ for some $j\le n$, then $P_n$ is the sum of the same quantity for periods $1,\dots,j$ and for periods $j+1,\dots,n$.
--   4. For every period $r$, let $N$ be the length of the clearing cycle that starts in period $r$, the number of periods from $r$ through the first clearing demand in period $r$ or later. Then $\mathbb P(N=k)=(1-\alpha)^{k-1}\alpha$ for every $k\ge1$.
--   5. $\mathbb EN=1/\alpha$.
--   6. A store that starts empty and never orders has expected total cost $g(0)/\alpha$ through the first clearing demand, where $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$.
--
--   These are the facts on clearing demands in Section 3.2 and Online Appendix A.3 on which Lemma 1 (Clearing Cycles) rests: a clearing demand has probability $\alpha\ge h/(p+h)>0$, empties the store under every policy whose stock is at most $z^*$, and splits the window packing of eq. (1) into clearing cycles, whose length is geometric with mean $1/\alpha$. The cycle cost $g(0)/\alpha$ of never ordering bounds $C^*_{\rm cyc}$ in Step 2 of the proof of Lemma 1.
--
--   **Formalization Note** Demands are those of a demand environment `S` (a filtration with each $D_t$ independent of the past), numbered from $0$, and $\alpha$ is `μ (Set.Ici (nvTarget μ h p))`; claim 1 compares its real value with $h/(p+h)$. Claims 2 and 3 are deterministic. Claim 2 holds for arbitrary real demands and targets, with the available stock `stockAfterOrder` and the stock on hand `preInv` of `perishable_inventory_dynamics`, starting from an empty store. In claim 3 the packing is `packing m n d y` over periods $0,\dots,n-1$ and the clearing date is $j<n$; the requests have no lower bound, and nonnegativity and the bound $z^*$ are assumed for the whole sequences, although only their first $n$ terms matter. In claims 4 to 6, $N$ is `clearingLength (fun i => S.D i ω) (nvTarget μ h p) pos`, with `pos` the period $r$: the least $N\ge1$ with $D_{r+N-1}\ge z^*$, or $0$ if there is none, an event of probability zero. $\mathbb EN$ and the cycle cost are lower Lebesgue integrals in $[0,\infty]$. Claim 6 uses the target $0$ in every period, so the store never orders, and $g(0)$ is `mismatch μ h p 0`, which enters through `ENNReal.ofReal`.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Section 3.2 (The Newsvendor Cap and Clearing Cycles), second paragraph (clearing demands, alpha >= h/(p+h), and the geometric cycle length with mean 1/alpha); Online Appendix A.3, second paragraph (a clearing demand empties every capped store, and the window packing splits into cycles) and Step 2 of the proof of Lemma 1 (g(0)/alpha, the expected cycle cost of never ordering).

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem clearing_cycle_facts (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (S : DemandEnv μ) :
    h / (p + h) ≤ (μ (Set.Ici (nvTarget μ h p))).toReal ∧
    (∀ (d y : ℕ → ℝ) (t : ℕ), stockAfterOrder m d y t ≤ nvTarget μ h p →
      nvTarget μ h p ≤ d t → ∀ k, preInv m d y (t + 1) k = 0) ∧
    (∀ (d y : ℕ → ℝ) (n j : ℕ), (∀ i, 0 ≤ d i) → (∀ i, y i ≤ nvTarget μ h p) → j < n →
      nvTarget μ h p ≤ d j →
      packing m n d y = packing m (j + 1) d y +
        packing m (n - (j + 1)) (fun i => d (j + 1 + i)) (fun i => y (j + 1 + i))) ∧
    (∀ pos k : ℕ, 1 ≤ k →
      S.P {ω | clearingLength (fun i => S.D i ω) (nvTarget μ h p) pos = k} =
        (1 - μ (Set.Ici (nvTarget μ h p))) ^ (k - 1) * μ (Set.Ici (nvTarget μ h p))) ∧
    (∀ pos : ℕ, ∫⁻ ω, (clearingLength (fun i => S.D i ω) (nvTarget μ h p) pos : ℝ≥0∞) ∂S.P =
      (μ (Set.Ici (nvTarget μ h p)))⁻¹) ∧
    ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun i => S.D i ω) (nvTarget μ h p) 0),
        ENNReal.ofReal (periodCost m h p w (fun i => S.D i ω) (fun _ => 0) t) ∂S.P =
      ENNReal.ofReal (mismatch μ h p 0) / μ (Set.Ici (nvTarget μ h p)) := by sorry

end PerishableInventory
