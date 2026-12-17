-- Prove2me | Theorems.hex_5d.hex_90.Thm_FillingPositions_corollary_1
-- name    : FillingPositions.corollary_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:01.923489+00:00
-- url     : https://prove2.me/theorems/5d90ba2b-d2c0-5d6b-85ca-93772db47864
-- title:
--   Corollary 1 — the top-down greedy common lottery min{q_k, 1 − Q_k} is optimal for V_fill
-- statement:
--   Suppose $1/F$ is convex and $D>0$. Let $q_k=\frac1D\frac{g(x_k)}{F(x_k)}$ and $Q_k=\min\{1,\sum_{k'=k+1}^{N-1}q_{k'}\}$. The direct mechanism $a(x_k;\theta_i)=\min\{q_k,1-Q_k\}$ if $\theta_i\le x_k$ and $0$ if $\theta_i>x_k$ is an optimal mechanism for $V_{\text{fill}}$.
--
--   Differences from the source:
--   - reading: an optimal direct mechanism for V_fill satisfies a(x_k; θ_i) = min{q_k, 1 − Q_k} if θ_i ≤ x_k, 0 otherwise → the mechanism given by this formula is (feasible and) optimal for V_fill; reason: 'every optimal mechanism has this form' fails when several common lotteries fill all positions; uniqueness is the separate remark after Corollary 2
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1}, lotteries in Δ(X ∪ {∅}) → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i), sub-probability vectors (nonnegative, total ≤ 1); reason: Lean convention; every instance of the model is covered
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Corollary 1, p. 19

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity

namespace FillingPositions

/-- **Corollary 1** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Corollary 1, p. 19). Suppose `1/F` is convex. Let
`q_k := (1/D) g(x_k)/F(x_k)` and `Q_k := min{1, Σ_{k' = k+1}^{N−1} q_{k'}}`. The direct mechanism
`a(x_k; θ_i) = min{q_k, 1 − Q_k}` if `θ_i ≤ x_k`, `0` if `θ_i > x_k`, is optimal for `V_fill`.

**Formalization Note.** "An optimal direct mechanism for `V_fill` satisfies [the formula]" is
read as "the mechanism given by the formula is (feasible and) optimal for `V_fill`"; the reading
"every optimal mechanism has this form" is false in general (e.g. when all positions can be
filled, other common lotteries also fill them), and uniqueness is the separate claim after
Corollary 2. -/
theorem corollary_1 {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (hconv : ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i)) (D : ℝ) (hD : 0 < D) :
    IsOptimal Vfill f g D
      (commonLotteryOf (fun k => min ((1 / D) * (g k / cdf f k))
        (1 - min 1 (∑ k' ∈ Finset.Ioi k, (1 / D) * (g k' / cdf f k'))))) := by sorry

end FillingPositions
