-- Prove2me | Theorems.hex_4b.hex_22.Thm_FiniteEnergyPlane_exists_contDiffOn_det_ne_zero_closedBall_diff
-- name    : FiniteEnergyPlane.exists_contDiffOn_det_ne_zero_closedBall_diff
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:47:09.509801+00:00
-- url     : https://prove2.me/theorems/4b22b337-34be-54aa-9332-afee1b39cbdb
-- title:
--   A complement of a nonvanishing field on a punctured disk with prescribed boundary values
-- statement:
--   For $a,b\in\mathbb C^2$ write $\det(a,b)=a_1b_2-a_2b_1$. Let $\Gamma$ be a nonempty finite subset of the open unit disk, $\bar D$ the closed unit disk, and $\tau:\bar D\setminus\Gamma\to\mathbb C^2\setminus\{0\}$ smooth such that for each $w\in\Gamma$, $\operatorname{Re}\bigl((z-w)\tau_1(z)\bigr)>0$ for $z\ne w$ close to $w$. Let $v:\mathbb R\to\mathbb C^2$ be smooth and $1$-periodic with $\det(\tau(e^{2\pi it}),v(t))\neq0$ for all $t$. Then there is a smooth $\nu:\bar D\setminus\Gamma\to\mathbb C^2$ such that
--
--   * $\det(\tau(z),\nu(z))\ne0$ for all $z\in\bar D\setminus\Gamma$;
--   * $\nu(e^{2\pi it})=v(t)$ for all $t$;
--   * for each $w\in\Gamma$ there are $m\in\mathbb Z$ and a complex function $g$, smooth near $w$ with $g(w)\ne0$, such that $\nu(z)=\bigl(0,\;g(z)\,((z-w)/|z-w|)^m\bigr)$ for $z\neq w$ near $w$.
--
--   Role: complements of the tangent line of a punctured curve in a trivialized rank-two complex bundle, with prescribed boundary values and controlled behaviour at the punctures. No condition on the winding number of $\det(\tau,v)$ is imposed; the integers $m$ are part of the conclusion. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: smoothness is over $\mathbb R$, `ContDiffOn ℝ ∞` on the closed disk minus $\Gamma$; $e^{2\pi it}$ is `ccwLoop 1 t`. The statement is false for $\Gamma=\emptyset$ in general.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `Γ` be a nonempty finite subset of the open unit disk and `τ` a smooth nowhere zero map from
the closed unit disk minus `Γ` to `ℂ²`, with `Re((z - w) τ₁(z)) > 0` near each `w ∈ Γ`. Let `v` be a
smooth `1`-periodic loop in `ℂ²` with `det(τ(e^{2πit}), v(t)) ≠ 0` for all `t`; here
`det(a, b) = a₁ b₂ - a₂ b₁`. Then there is a smooth `ν` on the closed disk minus `Γ` with `det(τ, ν) ≠ 0`
everywhere, `ν(e^{2πit}) = v(t)`, and near each `w ∈ Γ`
`ν(z) = (0, g(z) ((z - w)/|z - w|)^m)` for some integer `m` and some `g` smooth near `w`, `g(w) ≠ 0`. -/
theorem exists_contDiffOn_det_ne_zero_closedBall_diff (Γ : Finset ℂ)
    (hΓ : (Γ : Set ℂ) ⊆ ball 0 1) (hne : Γ.Nonempty) (τ : ℂ → ℂ × ℂ)
    (hτ : ContDiffOn ℝ ∞ τ (closedBall 0 1 \ (Γ : Set ℂ)))
    (hτ0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), τ z ≠ 0)
    (hend : ∀ w ∈ Γ, ∃ r > 0, ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r → 0 < ((z - w) * (τ z).1).re)
    (v : ℝ → ℂ × ℂ) (hv : ContDiff ℝ ∞ v) (hvp : Function.Periodic v 1)
    (hdet : ∀ t : ℝ, (τ (ccwLoop 1 t)).1 * (v t).2 - (τ (ccwLoop 1 t)).2 * (v t).1 ≠ 0) :
    ∃ ν : ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ ν (closedBall 0 1 \ (Γ : Set ℂ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), (τ z).1 * (ν z).2 - (τ z).2 * (ν z).1 ≠ 0) ∧
      (∀ t : ℝ, ν (ccwLoop 1 t) = v t) ∧
      ∀ w ∈ Γ, ∃ (m : ℤ) (g : ℂ → ℂ) (r : ℝ), 0 < r ∧ ContDiffOn ℝ ∞ g (ball w r) ∧ g w ≠ 0 ∧
        ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
          ν z = (0, g z * ((z - w) / (‖z - w‖ : ℂ)) ^ m) := by
  sorry

end FiniteEnergyPlane
