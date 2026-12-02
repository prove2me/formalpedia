-- Prove2me | Theorems.hex_a3.hex_f9.Thm_PowerOfDUniversality_Diffusion_cjsq_l1_bound
-- name    : PowerOfDUniversality.Diffusion.cjsq_l1_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:23:06.177037+00:00
-- url     : https://prove2.me/theorems/a3f99c26-bc5b-5e54-a397-876a6c4dbcaf
-- title:
--   Sandwich in $\ell_1$: $\|\bar Q^{C}-\bar Q^{J}\|_1\le(2k+1)(\|\bar Q^{M}-\bar Q^{J}\|_1+L^M/\sqrt N)+2\sum_{i>k}\bar Q^J_i$
-- statement:
--   Consider three S-coupled systems with $N$ servers and buffer $b$, started from the same occupancy state and driven by the same events: JSQ, a scheme from the class CJSQ$(n)$, and MJSQ$(n)$. More generally, consider any three mark-based dispatch rules whose ordered positions satisfy, at each of the first $n$ events,
--   $$1\le n_{J}\le n_{C}\le n_{M}\le N,$$
--   with departures at a common position in $\{1,\dots,N\}$. Let $\bar Q^{J},\bar Q^{C},\bar Q^{M}$ be the diffusion-scaled occupancy vectors after these events ($\bar Q_1=-(N-Q_1)/\sqrt N$, $\bar Q_i=Q_i/\sqrt N$ for $i\ge2$), and let $L^{M}$ be the number of tasks discarded by the third system. Then for every level $k\ge1$,
--   $$\bigl\|\bar Q^{C}-\bar Q^{J}\bigr\|_1\le(2k+1)\Bigl(\bigl\|\bar Q^{M}-\bar Q^{J}\bigr\|_1+\frac{L^{M}}{\sqrt N}\Bigr)+2\sum_{i>k}\bar Q^{J}_i .$$
--
--   This turns the coordinatewise sandwich of Corollary 3.3 into a single $\ell_1$ estimate on the diffusion scale. It is the deterministic part of Claim (ii) of the proof of Proposition 5.1: a CJSQ$(n(N))$ scheme is close to JSQ whenever MJSQ$(n(N))$ is close to JSQ, MJSQ$(n(N))$ loses $o(\sqrt N)$ tasks, and JSQ has negligible mass above level $k$.
--
--   **Formalization Note** The states are `stateAfterRule` after $n$ events and $L^M$ is `lossAfterRule`. The $\ell_1$ distances are computed in $[0,\infty]$, and the tail $\sum_{i>k}\bar Q^J_i$ is written as the $\ell_1$ distance between $\bar Q^J$ and its truncation at level $k$.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, Corollary 3.3 (pp. 13-14) as used in the proof of Proposition 5.1, Claim (ii) (p. 32: 'using the lower and upper bounds in Corollary 3.3 we arrive at Claim (ii)')

import Mathlib
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **The ℓ¹ form of the sandwich of Corollary 3.3** (Mukherjee, Borst, van Leeuwaarden &
Whiting, arXiv:1612.00723v2, pp. 13–14 and the proof of Proposition 5.1, Claim (ii), p. 32).
Three S-coupled systems with `N` servers run, on common marks from a common occupancy state `Q₀`,
the rules `posJ ≤ posC ≤ posM` (JSQ, a scheme of CJSQ(n), MJSQ(n)) at each of the first `n`
events, with positions in `{1, …, N}`. For every level `k ≥ 1`, after `n` events the
diffusion-scaled states satisfy
`‖Q̄^C − Q̄^J‖₁ ≤ (2k + 1) (‖Q̄^M − Q̄^J‖₁ + L^M/√N) + 2 ∑_{i > k} Q̄^J_i`,
where `L^M` is the number of tasks discarded by the third system; the last term is the ℓ¹ distance
of `Q̄^J` from its truncation at level `k`. -/
theorem cjsq_l1_bound (b : ℕ∞) (N : ℕ) (posJ posC posM : Mark → ℕ) (Q₀ : ℕ → ℕ)
    (hQ : IsOccupancy N b Q₀) (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ posJ (M r) ∧ posJ (M r) ≤ posC (M r) ∧
        posC (M r) ≤ posM (M r) ∧ posM (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N))
    (k : ℕ) (hk : 1 ≤ k) :
    PowerOfDUniversality.Fluid.l1dist (diffScaled N (stateAfterRule b N posC Q₀ M n))
        (diffScaled N (stateAfterRule b N posJ Q₀ M n)) ≤
      ((2 * k + 1 : ℕ) : ℝ≥0∞) *
          (PowerOfDUniversality.Fluid.l1dist (diffScaled N (stateAfterRule b N posM Q₀ M n))
              (diffScaled N (stateAfterRule b N posJ Q₀ M n)) +
            ENNReal.ofReal ((lossAfterRule b N posM Q₀ M n : ℝ) / Real.sqrt N)) +
        2 * PowerOfDUniversality.Fluid.l1dist (diffScaled N (stateAfterRule b N posJ Q₀ M n))
          (fun i => if i ≤ k then diffScaled N (stateAfterRule b N posJ Q₀ M n) i else 0) := by
  sorry

end PowerOfDUniversality.Diffusion
