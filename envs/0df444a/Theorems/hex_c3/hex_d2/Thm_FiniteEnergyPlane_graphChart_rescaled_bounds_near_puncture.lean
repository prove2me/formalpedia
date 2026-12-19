-- Prove2me | Theorems.hex_c3.hex_d2.Thm_FiniteEnergyPlane_graphChart_rescaled_bounds_near_puncture
-- name    : FiniteEnergyPlane.graphChart_rescaled_bounds_near_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T09:39:27.266942+00:00
-- url     : https://prove2.me/theorems/c3d280b4-83df-5d20-ab0f-16e4ac5658cf
-- title:
--   Bounded geometry of a rescaled graph chart near a puncture
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $\Gamma_0$ a finite subset of the open unit disk, $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$, and let $\Phi$ be a graph chart of width $c$ around $(\Gamma_0,u_0)$ in the sense of the definition `FiniteEnergyPlane_GraphChart` (a tubular chart with $\Phi(z,0)=u_0(z)$, fibres over real $b$ on the unit circle in $e(B_\rho)$, and cylindrical asymptotics at the punctures). For $z\notin\Gamma_0$ with $\Phi(z,0)\ne0$ define the rescaled chart
--   $$\Phi_z(q_1,q_2)=\|\Phi(z,0)\|^{-1}\,\Phi\bigl(z+w(z)\,q_1,\;q_2\bigr).$$
--   Let $z_j\in\Gamma_0$. Then there are $\varepsilon>0$ and $r>0$ and, for every $n\in\mathbb{N}$, a constant $C$ such that for every $z$ with $0<|z-z_j|<\varepsilon$:
--   - $z\notin\Gamma_0$ and $\|Dw(z)\|\le C$;
--   - for every $b$ with $|b|<r$: $\Phi_z$ is smooth near $(0,b)$, $\|D^k\Phi_z(0,b)\|\le C$ for $0\le k\le n$, $\|\Phi_z(0,b)\|\ge C^{-1}$, and $\|v\|\le C\,\|D\Phi_z(0,b)v\|$ for all $v\in\mathbb{C}^2$.
--
--   Role: the graph chart has uniformly bounded geometry at the scale of the weight near each puncture; used for the estimates near the punctures in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: the graph chart condition is `IsGraphChart H e ρ Γ₀ u₀ c Φ` and `(Γ₀ : Set ℂ) ⊆ ball 0 1`; $w$ is `cylWeight Γ₀`; $\Phi_z$ is `fun q : ℂ × ℂ => ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)` (so $\Phi_z(0,b)=\|\Phi(z,0)\|^{-1}\Phi(z,b)$); "smooth near $(0,b)$" is `ContDiffAt ℝ ∞ _ (0, b)`, $D^k$ is `iteratedFDeriv ℝ k` and $D$ is `fderiv ℝ`. The order of quantifiers is `∃ ε > 0, ∃ r > 0, ∀ n, ∃ C, ∀ z, …`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15); cylindrical coordinates at the punctures

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: bounded geometry of a graph chart near a
puncture after rescaling. Let `Φ` be a graph chart of width `c` around `(Γ₀, u₀)` and `w₀ ∈ Γ₀`.
For `z` near `w₀` consider the chart `Φ_z (q) = ‖Φ (z, 0)‖⁻¹ • Φ (z + w(z) q.1, q.2)`,
`w = cylWeight Γ₀`. Then there are `ε, r > 0` and, for every order `n`, a constant `C` such that for
`0 < |z - w₀| < ε`: `z ∉ Γ₀`, `‖Dw(z)‖ ≤ C`, and at every `(0, b)` with `|b| < r` the chart `Φ_z` is
smooth, its derivatives of order at most `n` are bounded by `C`, `‖Φ_z (0, b)‖ ≥ C⁻¹`, and
`‖v‖ ≤ C ‖DΦ_z (0, b) v‖`. -/
theorem graphChart_rescaled_bounds_near_puncture (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ r > 0, ∀ n : ℕ, ∃ C : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      z ∉ (Γ₀ : Set ℂ) ∧ ‖fderiv ℝ (cylWeight Γ₀) z‖ ≤ C ∧ ∀ b ∈ ball (0 : ℂ) r,
        ContDiffAt ℝ ∞ (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b) ∧
        (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b)‖ ≤ C) ∧
        C⁻¹ ≤ ‖‖Φ (z, 0)‖⁻¹ • Φ (z, b)‖ ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b) v‖ := by
  sorry

end FiniteEnergyPlane
