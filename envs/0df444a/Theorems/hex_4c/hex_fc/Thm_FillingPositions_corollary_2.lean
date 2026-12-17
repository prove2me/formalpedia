-- Prove2me | Theorems.hex_4c.hex_fc.Thm_FillingPositions_corollary_2
-- name    : FillingPositions.corollary_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:28:17.987484+00:00
-- url     : https://prove2.me/theorems/4cfc66c8-7a1b-5d72-9a60-b54856e6216d
-- title:
--   Corollary 2 — under strict convexity every optimal direct mechanism is a common lottery
-- statement:
--   Suppose $1/F$ is strictly convex on $\Theta$, $V$ is strictly increasing on $\mathbb R^N_+$, $D>0$, and filling all positions is infeasible. Then every optimal direct mechanism is a common lottery.
--
--   Differences from the source:
--   - reading: V strictly increasing; 1/F strictly convex → strict monotonicity on ℝ^N_+ for the componentwise order; StrictConvexOnGrid; reason: neither notion is defined in print
--   - generalization: V upper semicontinuous (the standing assumption on every designer objective, p. 7) → no upper semicontinuity hypothesis; reason: the conclusion concerns every optimal mechanism, and the proof (pp. 43–44) argues from a given optimum without using existence; for upper semicontinuous V it is the printed statement
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1}, lotteries in Δ(X ∪ {∅}) → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i), sub-probability vectors (nonnegative, total ≤ 1); reason: Lean convention; every instance of the model is covered
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Corollary 2, p. 22

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity

namespace FillingPositions

/-- **Corollary 2** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Corollary 2, p. 22). Suppose `1/F` is strictly convex, `V` is strictly
increasing, and filling all positions is infeasible. Any optimal direct mechanism is a common
lottery.

**Formalization Note.** "Strictly convex" is `StrictConvexOnGrid` and "strictly increasing" is
strict monotonicity on `ℝ^N_+` (neither is defined in print); "filling all positions is
infeasible" is the definition of p. 21. -/
theorem corollary_2 {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (hsc : StrictConvexOnGrid (gridPt N) (fun i => 1 / cdf f i))
    (V : (Fin N → ℝ) → ℝ) (hV : StrictlyIncreasingOnOrthant V) (D : ℝ) (hD : 0 < D)
    (hfill : FillingAllInfeasible f g D) :
    ∀ a : Mechanism N, IsOptimal V f g D a → IsCommonLottery a := by sorry

end FillingPositions
