-- Prove2me | Theorems.hex_c2.hex_ba.Thm_AutobidInapprox_noreserve_equilibrium_basics
-- name    : AutobidInapprox.noreserve_equilibrium_basics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:30:06.443789+00:00
-- url     : https://prove2.me/theorems/c2bae2b3-4921-5fd5-9220-ad21adafeef2
-- title:
--   Equilibria of plain instances: second prices and full allocation
-- statement:
--   Definition 2.1 (p. 8) defines an autobidding equilibrium $(\boldsymbol m,\boldsymbol x)$ with $\boldsymbol m\in[1,M]^n$, $\boldsymbol x\in[0,1]^{n\times k}$. Its conditions are: only highest bidders win, a winner pays the second-highest bid, all goods are fully allocated, RoS holds, and pacing is maximal. The platform's equilibrium notion also allows the reserve prices of Remark 2.2 and Definition 3.16; under reserve prices an item may stay partly unsold.
--
--   This lemma records that on a *plain* instance (no reserve prices, no signals) with at least one autobidder, the equilibrium notion gives back Definition 2.1 exactly. Let $(\boldsymbol m,\boldsymbol x)$ be an autobidding equilibrium of such an instance. Then:
--
--   1. the price a winner $i$ pays per unit of item $j$ is the second-highest bid, which is nonnegative:
--   $$p_{ij}=\max_{i'\ne i}m_{i'}v_{i'j}\ \ge\ 0;$$
--   2. every item is fully allocated: $\sum_{i}x_{ij}=1$ for every item $j$;
--   3. consequently $\boldsymbol x$ is an allocation, with $x_{ij}\in[0,1]$ and every item fully allocated;
--   4. every multiplier lies in $[1,M]$.
--
--   These are the facts that arguments about plain instances, such as [Proposition 2.6](p2m:theorem/a86e6a68-4e43-5a88-9d7a-4f9b092951fd) and the Section 3 gadgets, use repeatedly.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 2.1 (p. 8), Items 1-3, and Remark 2.2 (p. 8)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Equilibria of plain instances** (arXiv:2602.09110v1, Definition 2.1, p. 8). On an instance with
no reserve prices or signals and at least one autobidder, an autobidding equilibrium `(m, x)`
satisfies Definition 2.1 verbatim: a winner pays the second highest bid
`p_{ij} = max_{i' ≠ i} m_{i'} v_{i'j} ≥ 0`, every item is fully allocated (`Σ_i x_{ij} = 1`), so `x`
is an allocation, and the multipliers lie in `[1, M]`. -/
theorem noreserve_equilibrium_basics {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hNR : I.NoReserve) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) :
    (∀ i j, I.price m i j = I.highestOther m i j ∧ 0 ≤ I.highestOther m i j) ∧
    (∀ j, ∑ i, x i j = 1) ∧ IsAllocation x ∧ (∀ i, 1 ≤ m i ∧ m i ≤ I.M) := by
  sorry
end AutobidInapprox
