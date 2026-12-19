-- Prove2me | Theorems.hex_69.hex_92.Thm_FiniteEnergyPlane_exists_isGraphChart_lift_of_normalFrame
-- name    : FiniteEnergyPlane.exists_isGraphChart_lift_of_normalFrame
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T07:55:31.203127+00:00
-- url     : https://prove2.me/theorems/6992c765-fd6c-5903-9e65-4287ad6ab1d8
-- title:
--   Graph chart from a transverse frame, with a continuous lift of the boundary fibres to the spanning disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped with Reeb field $R$, let $e:\mathbb C\to\mathbb R^4$ be smooth, $\rho\in\mathbb R$, $\bar D$ the closed unit disk and $\Gamma_0$ a finite subset of the open unit disk. Let $u_0:\bar D\setminus\Gamma_0\to\mathbb R^4\setminus\{0\}$ be smooth and $N:\bar D\setminus\Gamma_0\to L_{\mathbb R}(\mathbb C,\mathbb R^4)$ smooth, such that:
--
--   * (complement) $Du_0(z)a+N(z)b=0$ only for $a=b=0$, for every $z\in\bar D\setminus\Gamma_0$;
--   * (boundary) there are smooth $1$-periodic $c,v:\mathbb R\to\mathbb C$ with $|c(t)|<\rho$, $u_0(e^{2\pi it})=e(c(t))$ and $N(e^{2\pi it})1=De(c(t))v(t)$;
--   * (ends) for every $w\in\Gamma_0$ there are a periodic Reeb orbit $Q$ of period $T$, constants $d,c_1$, $b>0$ and a smooth $1$-periodic $M:\mathbb R\to L_{\mathbb R}(\mathbb C,\mathbb R^4)$ such that in the coordinates $z=w+e^{-2\pi(s+it)}$ the quantities $a(u_0)+Ts-d$, $\mathrm{proj}(u_0)-Q(-Tt+c_1)$ and $e^{-2(d-Ts)}N-M(t)$ decay like $e^{-bs}$ in $C^\infty$, and $p\,x+q\,R(x)+M(t)\beta=0$ at $x=Q(-Tt+c_1)$ only for $p=q=0$, $\beta=0$.
--
--   Then there are $c>0$ and a graph chart $\Phi$ of width $c$ around $(\Gamma_0,u_0)$ with fibres in $e(B_\rho)$ over the boundary circle (`IsGraphChart H e ρ Γ₀ u₀ c Φ`). Moreover the fibres over the boundary circle lift continuously to the parameter disk: there is a continuous $g:\mathbb R\times\mathbb R\to\mathbb C$ with $g(t,b)\in B_\rho$ and $\Phi(e^{2\pi it},b)=e(g(t,b))$ for all $t$ and all real $b$ with $|b|<c$.
--
--   Decay on the end means: $f(s,t)$ is smooth for large $s$ and for every $m$ there are $C,s_1$ with $\|D^mf(s,t)\|\le Ce^{-bs}$ for $s\ge s_1$ and all $t$ (`ExpDecayCInfty f b`).
--
--   Role: reduces the construction of tubular charts around a punctured disk to linear data along it. Neither holomorphy of $u_0$ nor complex linearity of $N$ is assumed. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $Du_0(z)$ is `fderivWithin ℝ u₀ (closedBall 0 1) z`; $a$ and $\mathrm{proj}$ along the end are `endA`, `endW` with `cylEndAt w`; the width is existentially quantified and its positivity is part of `IsGraphChart`. The lift is `∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c → g (t, b) ∈ ball 0 ρ ∧ Φ (ccwLoop 1 t, b) = e (g (t, b))`. It does not follow from `IsGraphChart`, because `e` is assumed injective only on the open disk `ball 0 ρ`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- A graph chart from a transverse frame. Let `S = H⁻¹(1) ⊂ ℝ⁴` be strictly star-shaped, `e : ℂ → ℝ⁴`
smooth, `Γ₀` a finite subset of the open unit disk, and `u₀` a smooth nowhere zero map on the closed unit
disk minus `Γ₀`. Let `N z : ℂ →L[ℝ] ℝ⁴` be a smooth family there, with `Du₀(z) a + N z b = 0` only for
`a = b = 0`. Let `c, v` be smooth `1`-periodic loops in `ℂ` with `c t ∈ B_ρ`, `u₀(e^{2πit}) = e(c t)` and
`N(e^{2πit}) 1 = De(c t)(v t)`. At each `w ∈ Γ₀`, in the coordinates `z = w + e^{-2π(s+it)}`, assume
that for some periodic Reeb orbit `(Q, T)`, some `d, c₁`, `b > 0` and a smooth `1`-periodic `M`, the
quantities `aCoord (u₀) + Ts - d`, `proj (u₀) - Q(-Tt + c₁)` and `e^{-2(d - Ts)} N - M(t)` decay like
`e^{-bs}` in `C^∞`, and that `x`, `R(x)`, `M(t)` are linearly independent at `x = Q(-Tt + c₁)`. Then
there is a graph chart of some width around `(Γ₀, u₀)`. Moreover the fibres over real `b` on the unit circle
lift continuously to the parameter disk: `Φ (e^{2πit}, b) = e (g (t, b))` for `|b| < c`, with `g` continuous
and values in `B_ρ`. -/
theorem exists_isGraphChart_lift_of_normalFrame (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (ρ : ℝ) (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (u₀ : ℂ → V 1) (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), u₀ z ≠ 0)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiffOn ℝ ∞ N (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hNinj : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ a b : ℂ,
      fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0)
    (c v : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) (hcp : Function.Periodic c 1)
    (hvp : Function.Periodic v 1)
    (hcv : ∀ t : ℝ, c t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c t) ∧
      N (ccwLoop 1 t) 1 = fderiv ℝ e (c t) (v t))
    (hend : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (d c₁ b : ℝ) (M : ℝ → ℂ →L[ℝ] V 1), 0 < b ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endA H u₀ (cylEndAt w) p + Q.T * p.1 - d) b ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endW H u₀ (cylEndAt w) p - Q.x (-(Q.T * p.2) + c₁)) b ∧
      ContDiff ℝ ∞ M ∧ Function.Periodic M 1 ∧
      ExpDecayCInfty (fun p : ℝ × ℝ =>
        Real.exp (-(2 * (d - Q.T * p.1))) • N (cylEndAt w p.1 p.2) - M p.2) b ∧
      ∀ (t p q : ℝ) (β : ℂ), p • Q.x (-(Q.T * t) + c₁) + q • reeb H (Q.x (-(Q.T * t) + c₁)) +
        M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ ∧
      ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)) := by
  sorry

end FiniteEnergyPlane
