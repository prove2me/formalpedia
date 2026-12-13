-- Prove2me | Theorems.hex_6c.hex_da.Thm_FiniteEnergyPlane_exists_tendsto_eq_of_continuousOn_ball
-- name    : FiniteEnergyPlane.exists_tendsto_eq_of_continuousOn_ball
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T21:28:05.441366+00:00
-- url     : https://prove2.me/theorems/6cda4180-7e91-512c-b79f-998871fb27ce
-- title:
--   A continuous real function on a disc has a level set with a non-isolated point
-- statement:
--   Let $B_r(z_1)\subset\mathbb{C}$ be an open disc, $r>0$, and let $c:B_r(z_1)\to\mathbb{R}$ be continuous. Then some level set of $c$ has a non-isolated point: there are $z\in B_r(z_1)$ and a sequence $s_k\in B_r(z_1)$ with
--   $$s_k\to z,\qquad s_k\neq z,\qquad c(s_k)=c(z)\quad\text{for all }k .$$
--
--   Role: a two-dimensional topological fact (a real function on a disc cannot separate points), used to produce non-isolated coincidences of maps of surfaces.
--
--   **Formalization Note** The hypothesis is `ContinuousOn c (ball z₁ r)` with `0 < r`; the conclusion is `∃ z ∈ ball z₁ r, ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 z) ∧ ∀ k, s k ∈ ball z₁ r ∧ s k ≠ z ∧ c (s k) = c z`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.14 and Section 10

import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- A continuous real function on a disc has a level set with a non-isolated point. -/
theorem exists_tendsto_eq_of_continuousOn_ball (c : ℂ → ℝ) (z₁ : ℂ) (r : ℝ) (hr : 0 < r)
    (hc : ContinuousOn c (ball z₁ r)) :
    ∃ z ∈ ball z₁ r, ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 z) ∧
      ∀ k, s k ∈ ball z₁ r ∧ s k ≠ z ∧ c (s k) = c z := by
  sorry

end FiniteEnergyPlane
