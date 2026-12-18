-- Prove2me | Theorems.hex_85.hex_6b.Thm_Nemytskii_exists_contDiffOn_lp_superposition_sub_zero
-- name    : Nemytskii.exists_contDiffOn_lp_superposition_sub_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-17T22:11:41.566915+00:00
-- url     : https://prove2.me/theorems/856b714f-4669-5251-8013-dbb37d9c751d
-- title:
--   C¹ superposition operators into L⁴, normalized at zero
-- statement:
--   Let $\mu$ be a measure on a separable metric space $\alpha$ (Borel $\sigma$-algebra) with $\mu(\alpha \setminus \Omega) = 0$ for an open set $\Omega$. Let $\Lambda, Y, E, F'$ be real normed spaces, $\iota : Y \to (\alpha \to E)$ linear with each $\iota y$ continuous on $\Omega$, $\sup_\Omega\|\iota y\| \le C\|y\|$ and $\|\iota y\|_{L^4(\mu)} \le C\|y\|$, and let $\varepsilon > 0$ be such that $\|\iota y(z)\| < c$ for $z \in \Omega$ and $\|y\| < \varepsilon$. Let $G : \Lambda \to \alpha \to E \to F'$ be such that for $p \in B(p_0, r)$ the map $(z,a) \mapsto G(p,z,a)$ is continuous on $\Omega \times B(0,c)$, and for $z \in \Omega$ the map $(p,a) \mapsto G(p,z,a)$ is $C^3$ on $B(p_0,r) \times B(0,c)$ with derivatives of orders $1,2,3$ bounded by $K$. Then there is $T : \Lambda \times Y \to L^4(\mu; F')$, $C^1$ on $B(p_0,r) \times B(0,\varepsilon)$, with
--   $$T(p,y) = \big[z \mapsto G(p,z,\iota y(z)) - G(p,z,0)\big] \quad \mu\text{-a.e., for } (p,y) \in B(p_0,r)\times B(0,\varepsilon).$$
--
--   **Role.** Differentiability of superposition operators on spaces of functions with both sup and $L^4$ control (e.g. weighted Sobolev spaces on punctured surfaces), in a form that allows an infinite measure: the nonlinearity is normalized by its value at $a = 0$.
--
--   **Formalization Note.** The measure space is `α` with `[PseudoMetricSpace α] [SecondCountableTopology α] [BorelSpace α]`; $\mu(\Omega^c) = 0$ is `μ Ωᶜ = 0`; $\iota$ is `Y →ₗ[ℝ] (α → E)`; the $L^4$ bound is stated with `eLpNorm`; derivatives are `iteratedFDeriv ℝ k` of `fun w : Λ × E => G w.1 z w.2`.
-- source:
--   Superposition (Nemytskii) operators on Lebesgue spaces; cf. J. Appell, P. Zabrejko, Nonlinear Superposition Operators (CUP 1990); used in H. Hofer, K. Wysocki, E. Zehnder, Ann. IHP 13 (1996) (HWZ III)

import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **`C¹` superposition operators into `L⁴`, normalized at `a = 0`.** Let `μ` be a measure on a
separable metric space `α`, carried by an open set `Ω`. Let `ι` be a linear map from a normed
space `Y` to functions `α → E`, continuous on `Ω`, with `sup_Ω ‖ι y‖ ≤ C ‖y‖` and
`‖ι y‖_{L⁴(μ)} ≤ C ‖y‖`, and let `ε > 0` be such that `‖ι y‖ < c` on `Ω` for `‖y‖ < ε`.
Let `G : Λ → α → E → F'` (normed `Λ`) be continuous in `(z, a)` on `Ω × B(0, c)` and `C³` in
`(p, a)` on `B(p₀, r) × B(0, c)`, with derivatives of orders `1, 2, 3` bounded by `K` uniformly
in `z ∈ Ω`. Then `(p, y) ↦ [z ↦ G p z (ι y z) - G p z 0] ∈ L⁴(μ; F')` is well defined and `C¹`
on `B(p₀, r) × B(0, ε)`. -/
theorem exists_contDiffOn_lp_superposition_sub_zero
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α)
    (hΩ : IsOpen Ω) (hμ : μ Ωᶜ = 0)
    {Λ Y E F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖)
    (hιL : ∀ y, eLpNorm (ι y) 4 μ ≤ ENNReal.ofReal (C * ‖y‖))
    (G : Λ → α → E → F') (p₀ : Λ) (r c K ε : ℝ) (hε : 0 < ε)
    (hεc : ∀ y ∈ ball (0 : Y) ε, ∀ z ∈ Ω, ‖ι y z‖ < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E => G p w.1 w.2) (Ω ×ˢ ball (0 : E) c))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 3 (fun w : Λ × E => G w.1 z w.2) (ball p₀ r ×ˢ ball (0 : E) c))
    (hbd : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ‖iteratedFDeriv ℝ k (fun w : Λ × E => G w.1 z w.2) w‖ ≤ K) :
    ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ, T w z = G w.1 z (ι w.2 z) - G w.1 z 0 := by
  sorry

end Nemytskii
