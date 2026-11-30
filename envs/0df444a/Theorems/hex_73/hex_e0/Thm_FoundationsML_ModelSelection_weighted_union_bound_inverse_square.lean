-- Prove2me | Theorems.hex_73.hex_e0.Thm_FoundationsML_ModelSelection_weighted_union_bound_inverse_square
-- name    : FoundationsML.ModelSelection.weighted_union_bound_inverse_square
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:27:59.514806+00:00
-- url     : https://prove2.me/theorems/73e0da0b-fec3-549e-88b1-c7c4eecdd88b
-- title:
--   Countable union bound with weights $1/k^2$
-- statement:
--   The countable union bound with inverse-square weights.
--
--   Let $\mu$ be a measure on a measurable space $\Omega$, let $(A_k)_{k\ge1}$ be events, and let $a\ge0$. Suppose that the complement of each event is small, with a budget decaying like $1/k^2$:
--   $$\mu(A_k^{\mathrm c})\le\frac{a}{k^2}\qquad(k\ge1).$$
--   Then all the events hold simultaneously except on a set of measure at most $2a$:
--   $$\mu\Big(\Big(\bigcap_{k\ge1}A_k\Big)^{\mathrm c}\Big)\le\sum_{k\ge1}\frac a{k^2}=\frac{\pi^2}{6}\,a\le2a.$$
--
--   This is Eq. (4.5) in the proof of the SRM guarantee (Theorem 4.2). There $A_k$ is the event that the uniform deviation bound for $H_k$ holds at accuracy $\varepsilon/2+\sqrt{\log k/m}$, and $a=e^{-m\varepsilon^2/2}$; see `srm_union_bound_weight`. The same pattern underlies every structural risk minimization or model-selection argument over a countable family.
--
--   **Formalization Note.** The intersection is written $\bigcap_{k\in\mathbb N}A_{k+1}$. $\mu$ is applied to arbitrary sets as an outer measure, so no measurability of the $A_k$ is assumed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67, Eq. (4.5)

import Mathlib

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The countable union bound with weights `1/k²` in the proof of Theorem 4.2 (SRM; Mohri,
Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 67, Eq. (4.5)):
if `μ(A_kᶜ) ≤ a/k²` for all `k ≥ 1`, then `μ((⋂_{k≥1} A_k)ᶜ) ≤ 2a`. -/
theorem weighted_union_bound_inverse_square {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Set Ω)
    (a : ℝ) (ha : 0 ≤ a)
    (hA : ∀ k : ℕ, 1 ≤ k → μ (A k)ᶜ ≤ ENNReal.ofReal (a / (k : ℝ) ^ 2)) :
    μ (⋂ k : ℕ, A (k + 1))ᶜ ≤ ENNReal.ofReal (2 * a) := by sorry

end FoundationsML.ModelSelection
