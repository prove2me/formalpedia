-- Prove2me | Theorems.hex_4d.hex_80.Thm_FillingPositions_proposition_3
-- name    : FillingPositions.proposition_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:21.519457+00:00
-- url     : https://prove2.me/theorems/4d802b92-447e-5223-bd09-da824021420e
-- title:
--   Proposition 3 (MON) — the allocation probability is non-increasing in the type
-- statement:
--   In any feasible mechanism, the allocation probability $P(\theta_i)=\sum_{k=i}^{N-1}a(x_k;\theta_i)$ is non-increasing in $i$.
--
--   Differences from the source:
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1}, lotteries in Δ(X ∪ {∅}) → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i), sub-probability vectors (nonnegative, total ≤ 1); reason: Lean convention; every instance of the model is covered
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 3, p. 21

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis

namespace FillingPositions

/-- **Proposition 3 (MON)** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 3, p. 21). In any feasible mechanism, the
allocation probability `P(θ_i) = Σ_{k ≥ i} a(x_k; θ_i)` is non-increasing in `i`.

**Formalization Note.** "Non-increasing" is `Antitone` on the index `i : Fin N` (equivalently on
`θ_i`, which is increasing in `i`). -/
theorem proposition_3 {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (D : ℝ) (hD : 0 < D) (a : Mechanism N) (ha : IsFeasible f g D a) :
    Antitone (allocProb a) := by sorry

end FillingPositions
