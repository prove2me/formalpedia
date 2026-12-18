-- Prove2me | Theorems.hex_77.hex_d9.Thm_FillingPositions_proposition_1
-- name    : FillingPositions.proposition_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:47.541372+00:00
-- url     : https://prove2.me/theorems/77d9f20e-59c3-535b-bc63-30feb2f2dfd0
-- title:
--   Proposition 1 — under convex 1/F the designer problem reduces to a budget problem solved by a common lottery
-- statement:
--   Suppose $1/F$ is convex and $V$ is upper semicontinuous on $\mathbb R^N_+$, $D>0$. The budget problem $\max V(s)$ over $s\in\mathbb R^N_+$ with $\sum_k s_k/F(x_k)\le D$ and $s_k\le g(x_k)$ has a maximizer, and for every maximizer $s$ the common lottery $\tilde a(x_k)=s_k/(DF(x_k))$ is a common lottery with $s(\tilde a)=s$ that is an optimal mechanism.
--
--   Differences from the source:
--   - reading: an optimal mechanism is the common lottery a with s(a) solving the budget problem → (i) the budget problem has a maximizer; (ii) for every maximizer s the common lottery ã(x_k) = s_k/(D F(x_k)) has s(ã) = s and is optimal; reason: the proposition asserts existence and the form of the optimum (A.5 gives ã)
--   - reading: any designer objective V → every V upper semicontinuous on ℝ^N_+; reason: the paper's standing assumption on V (p. 7, fn 23); no monotonicity is assumed
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1}, lotteries in Δ(X ∪ {∅}) → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i), sub-probability vectors (nonnegative, total ≤ 1); reason: Lean convention; every instance of the model is covered
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 1, p. 18

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity

namespace FillingPositions

/-- **Proposition 1** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 1, p. 18). Suppose `1/F` is convex. An optimal mechanism
for the designer is the common lottery `a` whose accepted masses `s(a) ∈ ℝ^N_+` solve
`max V(s)` subject to `Σ_k s_k / F(x_k) ≤ D` and `s_k ≤ g(x_k)` for all `k`.

**Formalization Note.** Read as: (i) the budget problem has a maximizer (`V` upper
semicontinuous, the budget set compact); (ii) for every maximizer `s`, the common lottery
`ã(x_k) = s_k / (D F(x_k))` (A.5) is a common lottery in `Δ(X ∪ {∅})`, has `s(ã) = s`, and is
optimal among all feasible mechanisms. -/
theorem proposition_1 {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (hconv : ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i))
    (V : (Fin N → ℝ) → ℝ) (hV : UpperSemicontinuousOn V (nonnegOrthant N)) (D : ℝ) (hD : 0 < D) :
    (∃ s ∈ budgetSet f g D, ∀ s' ∈ budgetSet f g D, V s' ≤ V s) ∧
    ∀ s ∈ budgetSet f g D, (∀ s' ∈ budgetSet f g D, V s' ≤ V s) →
      IsCommonLottery (commonLotteryOf (fun k => s k / (D * cdf f k))) ∧
      acceptedMass f D (commonLotteryOf (fun k => s k / (D * cdf f k))) = s ∧
      IsOptimal V f g D (commonLotteryOf (fun k => s k / (D * cdf f k))) := by sorry

end FillingPositions
