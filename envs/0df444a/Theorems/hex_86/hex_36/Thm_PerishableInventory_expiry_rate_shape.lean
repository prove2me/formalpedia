-- Prove2me | Theorems.hex_86.hex_36.Thm_PerishableInventory_expiry_rate_shape
-- name    : PerishableInventory.expiry_rate_shape
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T01:33:55.843802+00:00
-- url     : https://prove2.me/theorems/86363480-2b57-4cd6-a10f-bc0bd8675dcf
-- title:
--   Shape of the expiry rate $W(s)$: convex, nondecreasing and $1/m$-Lipschitz
-- statement:
--   Let the daily demands be i.i.d. with law $\mu$, nonnegative and with finite mean, and let the shelf life be $m\ge1$. For a fixed target $s\ge0$, let $P_n(s)$ be the largest total surplus of disjoint complete lifetime windows in $n$ periods when every request equals $s$ (eq. (1)), and let
--   $$W(s)=\lim_{n\to\infty}\frac{\mathbb E P_n(s)}{n}$$
--   be the mean expiry per period of the base stock $s$ (Proposition 1). Then, on $[0,\infty)$,
--
--   1. $W$ is nondecreasing;
--   2. $W$ is convex;
--   3. $W$ is Lipschitz continuous with constant at most $1/m$: $W(s')-W(s)\le(s'-s)/m$ for $0\le s\le s'$.
--
--   So an extra unit of stock adds at most $1/m$ to mean expiry. The reason given in the paper is that $P_n$ is convex and nondecreasing in the requests (eq. (2) and the paragraph after it), and that raising a constant target by one unit increases the total surplus of any collection by at most $\lfloor n/m\rfloor$.
--
--   **Formalization Note** The statement is made in a demand environment `S` for any function $W$ that is the limit of $\mathbb E P_n(s)/n$ for every $s\ge0$; the limit exists by Proposition 1, so the hypothesis is satisfiable, and it determines $W$ on $[0,\infty)$. Together with monotonicity, item 3 gives $|W(s')-W(s)|\le|s'-s|/m$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 3.1, paragraph after eq. (2), p. 8; Online Appendix A.2, p. ec3.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem expiry_rate_shape (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ s, 0 ≤ s →
      Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n)
        atTop (nhds (W s))) :
    MonotoneOn W (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) W ∧
      ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → W s' - W s ≤ (s' - s) / m := by sorry

end PerishableInventory
