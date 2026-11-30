-- Prove2me | Theorems.hex_7b.hex_51.Thm_LCAntiConc_normalized_logconcave_has_bounded_mode
-- name    : LCAntiConc.normalized_logconcave_has_bounded_mode
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T12:30:59.338135+00:00
-- url     : https://prove2.me/theorems/7b515cc1-a83f-597e-be42-243e4108c585
-- title:
--   Absolute mode bounds for continuous log-concave densities
-- statement:
--   There are absolute positive constants $M$ and $R$ such that every continuous log-concave probability density on $\mathbb R$ with mean zero and variance one attains a global maximum at some $m$. Its value satisfies $3/16\le f(m)\le M$ and the location satisfies $|m|\le R$.
-- source:
--   Stefan Tiegel, Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions, STOC 2027 submission, proof of Lemma 4.13 (integral bound), manuscript p. 30, PDF p. 32, sha256 7164444e9fa51f247fa845009f69b75f9250de4aba889eb2a34db4b7d8657892. The paper cites Saumard–Wellner (2014) for bounded peak and mode location. This scalar formulation gives an elementary proof with continuity and an explicit lower bound on the peak. https://doi.org/10.1214/14-SS107

import Mathlib
open MeasureTheory

namespace LCAntiConc

theorem normalized_logconcave_has_bounded_mode :
    ∃ M > 0, ∃ R > 0, ∀ f : ℝ → ℝ,
      Continuous f → (∀ x, 0 ≤ f x) →
      Integrable f → Integrable (fun x => x * f x) → Integrable (fun x => x ^ 2 * f x) →
      (∫ x, f x) = 1 → (∫ x, x * f x) = 0 → (∫ x, x ^ 2 * f x) = 1 →
      (∀ x y, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) * x + θ * y)) →
      ∃ m, 3 / 16 ≤ f m ∧ f m ≤ M ∧ |m| ≤ R ∧ (∀ x, f x ≤ f m) := by sorry
end LCAntiConc
