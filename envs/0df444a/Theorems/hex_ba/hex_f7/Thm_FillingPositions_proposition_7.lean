-- Prove2me | Theorems.hex_ba.hex_f7.Thm_FillingPositions_proposition_7
-- name    : FillingPositions.proposition_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:28:35.899207+00:00
-- url     : https://prove2.me/theorems/baf719cf-53af-5cc2-b4ca-fa126d814773
-- title:
--   Proposition 7 — with independent intensities, an optimal mechanism is a common lottery
-- statement:
--   In the model of Section 5 with finite $\Gamma$, suppose the outside option $v$ and the intensity $\gamma$ are independent, every outside-option quality has positive probability, $g$ is a pmf, and $1/H(u^{-1}(\cdot;\gamma))$ is convex on $u(Q;\gamma)$ for every $\gamma\in\Gamma$. Then for every upper semicontinuous objective $V$ and every $D>0$ there is an optimal mechanism that is a common lottery (one lottery for all $\gamma$).
--
--   Differences from the source:
--   - encoding: finite Γ, qualities q_0 < … < q_{N−1}, u(·; γ) strictly increasing, 1/H(u^{−1}(·; γ)) convex on u(Q; γ), independence of v and γ → [Fintype Γ]; u γ k = u(q_k; γ) with StrictMono (u γ); ConvexOnGrid (u γ) (k ↦ 1/H(q_k)); h i γ = h_Q(q_i) h_Γ(γ); reason: Lean convention; only the utilities at Q enter the model
--   - reading: the baseline's full-support assumption on the type distribution → every outside-option quality has positive probability, h_Q(q_i) > 0; reason: fn 34: the constraints are 'analogous to those in our baseline model', where f has full support; it makes 1/H defined
--   - reading: any designer objective V → every V upper semicontinuous on ℝ^N_+; reason: the paper's standing assumption on V (p. 7, fn 23); no monotonicity is assumed
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 7, p. 24

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_0d.hex_10.Def_FillingPositions_Ordinal
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity

namespace FillingPositions

/-- **Proposition 7** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 7, p. 24). Suppose `v` and `γ` are independent and
`1/H(u^{−1}(·; γ))` is convex on `u(Q; γ)` for all `γ ∈ Γ`. For any designer objective `V` and
agent mass `D`, there is an optimal mechanism that is a common lottery.

**Formalization Note.**
* `Γ` is finite; the independence of `v` and `γ` (p. 23, standing for Proposition 7) is
  `h(q_i, γ) = h_Q(q_i) h_Γ(γ)`; IC runs over all `(q_i, γ) → (q_j, γ')`; the common lottery does
  not depend on `γ`.
* `u γ k = u(q_k; γ)`, strictly increasing in `k`; convexity of `1/H(u^{−1}(·; γ))` on `u(Q; γ)` is
  `ConvexOnGrid (u γ) (k ↦ 1/H(q_k))`.
* Full support of the outside-option marginal (`h_Q(q_i) > 0`) carries over from the baseline
  (fn 34) so that `1/H` is defined. `V` is upper semicontinuous on `ℝ^N_+`, `D > 0`. -/
theorem proposition_7 {N : ℕ} {Γ : Type*} [Fintype Γ] (u : Γ → Fin N → ℝ)
    (hu : ∀ γ, StrictMono (u γ)) (h : Fin N → Γ → ℝ) (hh : IsJointPMF h)
    (hfull : ∀ i, 0 < outsideMarginal h i) (hind : IsIndependent h) (g : Fin N → ℝ)
    (hg : IsPMF g) (hconv : ∀ γ, ConvexOnGrid (u γ) (fun k => 1 / outsideCdf h k)) :
    ∀ V : (Fin N → ℝ) → ℝ, UpperSemicontinuousOn V (nonnegOrthant N) → ∀ D : ℝ, 0 < D →
      ∃ b : OrdMechanism N Γ, IsOptimalOrd V u h g D b ∧ IsCommonLotteryOrd b := by sorry

end FillingPositions
