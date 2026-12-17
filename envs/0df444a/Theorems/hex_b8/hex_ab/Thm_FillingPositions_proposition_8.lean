-- Prove2me | Theorems.hex_b8.hex_ab.Thm_FillingPositions_proposition_8
-- name    : FillingPositions.proposition_8
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:42.825614+00:00
-- url     : https://prove2.me/theorems/b8abbe9e-0c8d-59d1-b365-77ad13d81457
-- title:
--   Proposition 8 (corrected: boundary cases when g(x_k) = 0) — KKT characterization of the optimal common lottery
-- statement:
--   Suppose $1/F$ is convex and $V$ is concave on $\mathbb R^N_+$ and differentiable at every point of $\mathbb R^N_+$; $D>0$. Let $a$ be a common lottery whose accepted masses $s=s(a)$ form a feasible allocation vector ($s_k\in[0,g(x_k)]$, $\sum_k s_k/F(x_k)\le D$). Then $a$ is an optimal mechanism if and only if there is $\lambda\ge0$ with $\lambda\big(\sum_k s_k/F(x_k)-D\big)=0$ and, for all $k$: (i) if $0<s_k<g(x_k)$ then $V_k(s)=\lambda/F(x_k)$; (ii) if $s_k=0<g(x_k)$ then $V_k(s)\le\lambda/F(x_k)$; (iii) if $0<s_k=g(x_k)$ then $V_k(s)\ge\lambda/F(x_k)$.
--
--   Differences from the source:
--   - correction: (ii) if s_k = 0 then V_k(s) ≤ λ/F(x_k); (iii) if s_k = g(x_k) then V_k(s) ≥ λ/F(x_k) → (ii) only when also s_k < g(x_k); (iii) only when also s_k > 0; reason: fn 14 allows g(x_k) = 0, and then the printed 'only if' fails: N = 2, f = (1/2, 1/2), g = (0, 1), D = 10, V = V_fill, s = (0, 1) is optimal with slack budget (λ = 0) but (ii) demands 1 ≤ 0 (DISPROOF.md); in the KKT proof on p. 47 both α_k, β_k ≥ 0 are free when both bounds bind. When every g(x_k) > 0 this is the printed statement, and the 'if' direction is more general than printed
--   - reading: V concave and differentiable, V_k(s) → ConcaveOn ℝ^N_+ and DifferentiableAt every point of ℝ^N_+; V_k(s) = fderiv ℝ V s (Pi.single k 1); reason: differentiability on the closed orthant is not defined in print; this is the standard reading (V differentiable on a neighbourhood of each point)
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1}, lotteries in Δ(X ∪ {∅}) → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i), sub-probability vectors (nonnegative, total ≤ 1); reason: Lean convention; every instance of the model is covered
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 8, p. 47

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity

namespace FillingPositions

/-- **Proposition 8** (corrected: case (ii) only when `s_k < g(x_k)`, case (iii) only when
`s_k > 0`) (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 8, p. 47). Suppose `1/F` is convex and `V` is concave and
differentiable. The common lottery `a` with feasible allocation vector `s` is an optimal
mechanism if and only if there is `λ ≥ 0` with `λ(Σ_k s_k/F(x_k) − D) = 0` and, for all `k`,
(i) if `s_k ∈ (0, g(x_k))` then `V_k(s) = λ/F(x_k)`; (ii) if `s_k = 0 < g(x_k)` then
`V_k(s) ≤ λ/F(x_k)`; (iii) if `s_k = g(x_k) > 0` then `V_k(s) ≥ λ/F(x_k)`.

**Formalization Note.**
* Correction. Footnote 14 allows `g(x_k) = 0`; then `s_k = 0 = g(x_k)`, the printed (ii) and
  (iii) both apply and force `V_k(s) = λ/F(x_k)`, and the printed "only if" fails: `N = 2`,
  `f = (1/2, 1/2)`, `g = (0, 1)`, `D = 10`, `V = V_fill`, `s = (0, 1)` is optimal, the budget is
  slack so `λ = 0`, but (ii) demands `V_0 = 1 ≤ 0` (DISPROOF.md). In the KKT derivation (p. 47)
  `α_k, β_k ≥ 0` are both free when both bounds bind, so the printed cases (ii) and (iii) are
  applied only when the other bound is slack. When every `g(x_k) > 0` this is the printed
  statement, and the "if" direction is at least as general as printed.
* "`V` concave and differentiable" on `ℝ^N_+`: `ConcaveOn ℝ ℝ^N_+ V` and `V` differentiable
  (`DifferentiableAt`) at every point of `ℝ^N_+`; `V_k(s) = fderiv ℝ V s (Pi.single k 1)`.
* "The common lottery `a` with feasible allocation vector `s`": `a` is a common lottery, `s(a) = s`
  and `s` is in the budget set of Proposition 1. -/
theorem proposition_8 {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (hconv : ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i))
    (V : (Fin N → ℝ) → ℝ) (hVc : ConcaveOn ℝ (nonnegOrthant N) V)
    (hVd : ∀ s ∈ nonnegOrthant N, DifferentiableAt ℝ V s) (D : ℝ) (hD : 0 < D)
    (a : Mechanism N) (ha : IsCommonLottery a) (s : Fin N → ℝ) (hsa : acceptedMass f D a = s)
    (hs : s ∈ budgetSet f g D) :
    IsOptimal V f g D a ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ lam * (∑ k, s k / cdf f k - D) = 0 ∧
        ∀ k : Fin N,
          (0 < s k ∧ s k < g k → partialDeriv V s k = lam / cdf f k) ∧
          (s k = 0 ∧ s k < g k → partialDeriv V s k ≤ lam / cdf f k) ∧
          (s k = g k ∧ 0 < s k → lam / cdf f k ≤ partialDeriv V s k) := by sorry

end FillingPositions
