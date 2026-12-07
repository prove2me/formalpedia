-- Prove2me | Theorems.hex_84.hex_1c.Thm_FiniteEnergyPlane_comp_family_C1_estimates
-- name    : FiniteEnergyPlane.comp_family_C1_estimates
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:55:08.028068+00:00
-- url     : https://prove2.me/theorems/841c2848-a843-5647-b77c-58355764bc5a
-- title:
--   Uniform first-order estimates for C^1 maps on the disk composed with a near-identity family of self-maps
-- statement:
--   Let $P$ be a finite-dimensional real normed space, $E$ a real normed space, $\bar D\subset\mathbb{C}$ the closed unit disk and $\rho>0$. Let $\Psi:P\times\mathbb{C}\to\mathbb{C}$, $(p,z)\mapsto\Psi_p(z)$, be of class $C^1$ (jointly, over $\mathbb{R}$) near every point of $\bar B_\rho(0)\times\bar D$, with $\Psi_0(z)=z$ for all $z$ and $\Psi_p(\bar D)\subset\bar D$ for $\|p\|\le\rho$. Let $u:\mathbb{C}\to E$ be $C^1$ on $\bar D$ and $\varepsilon>0$. Then there are $0<r\le\rho$, $\delta>0$ and $L\in\mathbb{R}$ such that for every $w:\mathbb{C}\to E$ that is $C^1$ on $\bar D$ with
--   $$|w(z)-u(z)|\le\delta,\qquad \|Dw(z)-Du(z)\|\le\delta\qquad(z\in\bar D)$$
--   (derivatives within $\bar D$) and all $p,q\in\bar B_r(0)$, $z\in\bar D$:
--   1. $|w(\Psi_p(z))-u(z)|\le\varepsilon$ and $\|D(w\circ\Psi_p)(z)-Du(z)\|\le\varepsilon$;
--   2. $\big|w(\Psi_p(z))-w(\Psi_q(z))-Du(z)\big[\partial_p\Psi_0(z)\,(p-q)\big]\big|\le\varepsilon\,\|p-q\|$, where $\partial_p\Psi_0(z)$ is the derivative of $p\mapsto\Psi_p(z)$ at $p=0$;
--   3. $|w(\Psi_p(z))-w(\Psi_q(z))|\le L\,\|p-q\|$.
--
--   Role: uniform control, over all maps $C^1$-close to a fixed one, of reparametrizations of the closed disk by a family of self-maps near the identity, and of their first-order dependence on the parameter; used to normalize such maps by disk automorphisms.
--
--   **Formalization Note** The $C^1$ hypothesis on $\Psi$ is `ContDiffAt ℝ 1` of the uncurried map at every `x : P × ℂ` with `‖x.1‖ ≤ ρ`, `‖x.2‖ ≤ 1`. $Du$, $Dw$, $D(w\circ\Psi_p)$ are `fderivWithin ℝ · (closedBall 0 1)`, and $\partial_p\Psi_0(z)$ is `fderiv ℝ (fun p => Ψ p z) 0`.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Set

/-- Uniform first-order estimates for maps on the closed unit disk `D̄` composed with a `C¹` family `Ψ p` of self-maps of `D̄` with `Ψ 0 = id`: for every `ε > 0` there are `r, δ > 0` and `L` such that, for every `w` that is `C¹` on `D̄` and `δ`-close to a fixed `C¹` map `u` in `C¹(D̄)` and all parameters `p, q` of norm at most `r`, `w ∘ Ψ p` is `ε`-close to `u` in `C¹(D̄)`, the difference `w ∘ Ψ p - w ∘ Ψ q` agrees with `Du · ∂ₚΨ(0)(p - q)` up to `ε ‖p - q‖`, and it is at most `L ‖p - q‖`. -/
theorem comp_family_C1_estimates {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : P → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hΨ : ∀ x : P × ℂ, ‖x.1‖ ≤ ρ → ‖x.2‖ ≤ 1 → ContDiffAt ℝ 1 (fun x : P × ℂ => Ψ x.1 x.2) x)
    (hΨ0 : ∀ z, Ψ 0 z = z)
    (hmaps : ∀ p : P, ‖p‖ ≤ ρ → ∀ z ∈ closedBall (0 : ℂ) 1, Ψ p z ∈ closedBall (0 : ℂ) 1)
    (u : ℂ → E) (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, r ≤ ρ ∧ ∃ δ > 0, ∃ L : ℝ, ∀ w : ℂ → E, ContDiffOn ℝ 1 w (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
        ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
      ∀ p ∈ closedBall (0 : P) r,
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w (Ψ p z) - u z‖ ≤ ε ∧
          ‖fderivWithin ℝ (fun z => w (Ψ p z)) (closedBall 0 1) z -
            fderivWithin ℝ u (closedBall 0 1) z‖ ≤ ε) ∧
        ∀ q ∈ closedBall (0 : P) r, ∀ z ∈ closedBall (0 : ℂ) 1,
          ‖w (Ψ p z) - w (Ψ q z) - fderivWithin ℝ u (closedBall 0 1) z
              (fderiv ℝ (fun p => Ψ p z) 0 (p - q))‖ ≤ ε * ‖p - q‖ ∧
          ‖w (Ψ p z) - w (Ψ q z)‖ ≤ L * ‖p - q‖ := by
  sorry

end FiniteEnergyPlane
