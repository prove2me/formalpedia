-- Prove2me | Theorems.hex_a6.hex_5a.Thm_FiniteEnergyPlane_exists_zero_of_approximatesLinearOn_closedBall
-- name    : FiniteEnergyPlane.exists_zero_of_approximatesLinearOn_closedBall
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:33:51.289631+00:00
-- url     : https://prove2.me/theorems/a65a6288-ff55-57ae-a0db-ee5a9d18bb76
-- title:
--   Zeros of maps close to an invertible linear map on a closed ball
-- statement:
--   Let $E$ be a real Banach space, $F$ a real normed space, $M:E\to F$ an invertible bounded linear map, $N=\|M^{-1}\|$, and $c\ge 0$ with $c<N^{-1}$. Let $r\ge 0$ and let $G:E\to F$ satisfy
--   $$\|G(p)-G(q)-M(p-q)\|\le c\,\|p-q\|\qquad(p,q\in\bar B_r(0))$$
--   and $\|G(0)\|\le (N^{-1}-c)\,r$. Then $G$ has a zero $p$ in $\bar B_r(0)$, and every $q\in\bar B_r(0)$ satisfies
--   $$\|q-p\|\le (N^{-1}-c)^{-1}\,\|G(q)\|.$$
--
--   Role: a quantitative zero-finding statement with an explicit stability bound, for families of maps that are uniformly close to one invertible linear map; used to choose normalizing parameters depending continuously on a map.
--
--   **Formalization Note** The closeness hypothesis is Mathlib's `ApproximatesLinearOn G (M : E →L[ℝ] F) (closedBall 0 r) c` with `c : ℝ≥0`; $N$ is `‖(M.symm : F →L[ℝ] E)‖₊`, and $N^{-1}-c$ is computed in `ℝ≥0`.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

namespace FiniteEnergyPlane

open Metric
open scoped NNReal

/-- A map that is close to an invertible linear map on a closed ball, with a small value at the center, has a zero in the ball, and the distance of any point of the ball to that zero is bounded by a constant times the size of the value of the map at the point. -/
theorem exists_zero_of_approximatesLinearOn_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E ≃L[ℝ] F) (c : ℝ≥0) (hc : c < ‖(M.symm : F →L[ℝ] E)‖₊⁻¹) (G : E → F) (r : ℝ)
    (hr : 0 ≤ r) (hG : ApproximatesLinearOn G (M : E →L[ℝ] F) (closedBall 0 r) c)
    (h0 : ‖G 0‖ ≤ (((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ : ℝ≥0) : ℝ) - c) * r) :
    ∃ p ∈ closedBall (0 : E) r, G p = 0 ∧ ∀ q ∈ closedBall (0 : E) r,
      ‖q - p‖ ≤ (((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ - c : ℝ≥0) : ℝ))⁻¹ * ‖G q‖ := by
  sorry

end FiniteEnergyPlane
