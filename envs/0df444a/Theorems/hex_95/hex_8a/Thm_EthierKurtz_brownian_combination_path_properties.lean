-- Prove2me | Theorems.hex_95.hex_8a.Thm_EthierKurtz_brownian_combination_path_properties
-- name    : EthierKurtz.brownian_combination_path_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:47:41.734001+00:00
-- url     : https://prove2.me/theorems/958ad7f4-60ae-4e9d-8c7a-8f6dc5bfbf0a
-- title:
--   Sublinear growth and no touching for combinations of Brownian motions
-- statement:
--   Let $B_{r,c}$ ($r\in\{0,1\}$, $c\in\{0,1,2\}$) be independent standard Brownian motions with continuous paths, $\lambda_{r,c}\in\mathbb R$, $\kappa_r>0$, $x_0\ge0$, and
--
--   $$
--   \beta(u)=\sum_{r,c}\lambda_{r,c}B_{r,c}(\kappa_ru).
--   $$
--
--   Then almost surely:
--
--   1. $\beta(u)/u\to0$ as $u\to\infty$;
--   2. if $\tau>0$ is the first time with $x_0+\beta(\tau)=0$ (that is, $x_0+\beta>0$ on $[0,\tau)$), then for every $\delta>0$ there is $u\in(\tau,\tau+\delta)$ with $x_0+\beta(u)<0$.
--
--   The second property says the level $-x_0$ is crossed, not merely touched, at its first hitting time; it guarantees that the absorbed clock $\sigma^\prime=x_0+\beta(\sigma)$ is the only limit of nonnegative approximations.
-- source:
--   Standard Brownian path properties (law of large numbers; a Brownian motion has no local minimum at a fixed level), used in the time-change proof of Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), https://doi.org/10.1002/9780470316658, Ch. 9 §2 Thm 2.1.

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
/-- Almost-sure path properties of a linear combination `β(u) = Σ λ_{rc} B_{rc}(κ_r u)` of
independent standard Brownian motions run at positive speeds: `β` grows sublinearly, and at
the first time `x₀ + β` reaches `0` (if it does) it immediately becomes negative, i.e. it
cannot touch the level and turn back. -/
theorem brownian_combination_path_properties
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin 2 → Fin 3 → ℝ≥0 → Ω → ℝ) (hB : ∀ r c, IsBrownianReal (B r c) P)
    (hBm : ∀ r c t, Measurable (B r c t))
    (hBc : ∀ r c w, Continuous (fun t => B r c t w))
    (hind : iIndepFun (fun (rc : Fin 2 × Fin 3) w (t : ℝ≥0) => B rc.1 rc.2 t w) P)
    (lam : Fin 2 → Fin 3 → ℝ) (κ : Fin 2 → ℝ) (hκ : ∀ r, 0 < κ r)
    (x₀ : ℝ) (hx₀ : 0 ≤ x₀) :
    ∀ᵐ w ∂P,
      Tendsto (fun u : ℝ≥0 =>
        (∑ r : Fin 2, ∑ c : Fin 3, lam r c * B r c (Real.toNNReal (κ r * u)) w) / u)
        atTop (𝓝 0) ∧
      ∀ τ : ℝ≥0, 0 < τ →
        x₀ + ∑ r : Fin 2, ∑ c : Fin 3, lam r c * B r c (Real.toNNReal (κ r * τ)) w = 0 →
        (∀ u < τ, 0 < x₀ + ∑ r : Fin 2, ∑ c : Fin 3, lam r c * B r c (Real.toNNReal (κ r * u)) w) →
        ∀ δ : ℝ≥0, 0 < δ → ∃ u, τ < u ∧ u < τ + δ ∧
          x₀ + ∑ r : Fin 2, ∑ c : Fin 3, lam r c * B r c (Real.toNNReal (κ r * u)) w < 0 := by sorry
