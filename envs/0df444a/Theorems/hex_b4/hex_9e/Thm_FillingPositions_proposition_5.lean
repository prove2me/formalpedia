-- Prove2me | Theorems.hex_b4.hex_9e.Thm_FillingPositions_proposition_5
-- name    : FillingPositions.proposition_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:54.216026+00:00
-- url     : https://prove2.me/theorems/b49e0bf0-a9e7-552e-b8e3-be7052a0adb8
-- title:
--   Proposition 5 — local upward IC constraints bind at every optimum; under strict convexity all downward ones too
-- statement:
--   Suppose $V$ is strictly increasing on $\mathbb R^N_+$, $D>0$, and filling all positions is infeasible. If $1/F$ is convex, then at every optimal mechanism every local upward constraint $\mathrm{IC}_{i,i+1}$ ($0\le i\le N-2$) binds. If $1/F$ is strictly convex, then at every optimal mechanism every constraint $\mathrm{IC}_{i,j}$ with $i\le N-2$ and $j<i$ or $j=i+1$ (all those not listed in Proposition 4) binds.
--
--   Differences from the source:
--   - reading: the constraints bind at the optimum → they hold with equality at every optimal mechanism; reason: the proof argues from an arbitrary optimum
--   - reading: V strictly increasing; 1/F strictly convex → strict monotonicity on ℝ^N_+ for the componentwise order; StrictConvexOnGrid (strict three-point inequality for distinct points); reason: neither notion is defined in print
--   - generalization: V upper semicontinuous (the standing assumption on every designer objective, p. 7) → no upper semicontinuity hypothesis; reason: the conclusion concerns every optimal mechanism, and the proof (pp. 43–44) argues from a given optimum without using existence; for upper semicontinuous V it is the printed statement
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1}, lotteries in Δ(X ∪ {∅}) → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i), sub-probability vectors (nonnegative, total ≤ 1); reason: Lean convention; every instance of the model is covered
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 5, p. 21

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity

namespace FillingPositions

/-- **Proposition 5** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 5, p. 21). Suppose `1/F` is convex, `V` is strictly
increasing, and filling all positions is infeasible. Then all local upward IC constraints bind at
the optimum. If `1/F` is strictly convex, then all IC constraints not listed in Proposition 4 (all
downward and local upward) bind at the optimum.

**Formalization Note.**
* "Bind at the optimum" = hold with equality at **every** optimal mechanism (for this `V`,
  `f`, `g`, `D`).
* First clause: `IC_{i,i+1}` for `0 ≤ i ≤ N−2`. Second clause: `IC_{i,j}` for `i ≤ N − 2` and
  `j < i` or `j = i + 1` (`IC_{N−1,j}` is in Proposition 4's list).
* "Strictly increasing" is strict monotonicity on `ℝ^N_+` for the componentwise order;
  "strictly convex" is `StrictConvexOnGrid` (neither is defined in print).
* Filling all positions is infeasible: no feasible mechanism has `s_k(a) = g(x_k)` for all `k`
  (p. 21). -/
theorem proposition_5 {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (V : (Fin N → ℝ) → ℝ) (hV : StrictlyIncreasingOnOrthant V) (D : ℝ) (hD : 0 < D)
    (hfill : FillingAllInfeasible f g D) :
    (ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i) →
      ∀ a : Mechanism N, IsOptimal V f g D a →
        ∀ i j : Fin N, (j : ℕ) = (i : ℕ) + 1 → ICBinds a i j) ∧
    (StrictConvexOnGrid (gridPt N) (fun i => 1 / cdf f i) →
      ∀ a : Mechanism N, IsOptimal V f g D a →
        ∀ i j : Fin N, (i : ℕ) + 2 ≤ N → (j < i ∨ (j : ℕ) = (i : ℕ) + 1) → ICBinds a i j) := by sorry

end FillingPositions
