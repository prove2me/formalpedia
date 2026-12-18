-- Prove2me | Theorems.hex_b1.hex_a0.Thm_UntelegraphableEnc_lemma_12
-- name    : UntelegraphableEnc.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:11.73033+00:00
-- url     : https://prove2.me/theorems/b1a06976-9ecb-51e7-a3ff-6b3cb7436253
-- title:
--   Lemma 12 — Gaussian integrals of a function of the direction reduce to spherical integrals
-- statement:
--   **Lemma 12.** Let $f:S^{n-1}\to\mathbb R$ be a function. Then
--   $$\int_{\mathbb R^n}f\Big(\frac v{\|v\|}\Big)e^{-\|v\|^2}\,d^nv=\frac12\Gamma(n/2)\int_{S^{n-1}}f(\Omega)\,d^{n-1}\Omega,\qquad \int_{\mathbb R^n}f\Big(\frac v{\|v\|}\Big)e^{-\|v\|^2}\|v\|^2\,d^nv=\frac n4\Gamma(n/2)\int_{S^{n-1}}f(\Omega)\,d^{n-1}\Omega,$$
--   where the integrations are with respect to the unnormalised Lebesgue measures (Lebesgue measure on $\mathbb R^n$ and the surface measure on $S^{n-1}$, of total mass $2\pi^{n/2}/\Gamma(n/2)$). Stated for $n\ge1$ and $f$ integrable on the sphere.
--
--   Differences from the source:
--   - reading: "$f:S^{n-1}\to\mathbb R$ a function" → $f$ integrable for the surface measure; reason: the integrals are not defined otherwise; the identities are about Lebesgue integrals
--   - encoding: $f$ defined on $S^{n-1}$ → $f$ defined on $\mathbb R^n$; only its values on the sphere enter; reason: $v/\|v\|$ leaves the sphere only at $v=0$, a null set, and the right side integrates over the sphere
--   - encoding: $S^{n-1}$, $n\in\mathbb N$ → $n\ge1$; reason: $S^{-1}$ is not a sphere; the case $n=0$ is undefined
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Lemma 12, p. 25

import Mathlib


open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Lemma 12** (arXiv:2510.00903v1, Lemma 12, p. 25). Let `f : S^{n−1} → ℝ` be a function. Then
`∫_{ℝⁿ} f(v/‖v‖) e^{−‖v‖²} dⁿv = ½Γ(n/2) ∫_{S^{n−1}} f(Ω) d^{n−1}Ω` and
`∫_{ℝⁿ} f(v/‖v‖) e^{−‖v‖²} ‖v‖² dⁿv = (n/4)Γ(n/2) ∫_{S^{n−1}} f(Ω) d^{n−1}Ω`,
where the integrations are with respect to the unnormalised Lebesgue measures.

`ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`, the surface measure on `S^{n−1}`
is `volume.toSphere` (total mass `2π^{n/2}/Γ(n/2)`), `n ≥ 1`, `f` is integrable on the sphere, and
`f` is given on all of `ℝⁿ` (only its values on the sphere matter: `v/‖v‖` leaves the sphere only at
`v = 0`). -/
theorem lemma_12 (n : ℕ) (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => f ω)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    (∫ v : EuclideanSpace ℝ (Fin n), f (‖v‖⁻¹ • v) * Real.exp (-‖v‖ ^ 2) =
        (1 / 2) * Real.Gamma (n / 2) *
          ∫ ω, f ω ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∧
    (∫ v : EuclideanSpace ℝ (Fin n), f (‖v‖⁻¹ • v) * Real.exp (-‖v‖ ^ 2) * ‖v‖ ^ 2 =
        ((n : ℝ) / 4) * Real.Gamma (n / 2) *
          ∫ ω, f ω ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by sorry

end UntelegraphableEnc
