-- Prove2me | Theorems.hex_79.hex_7c.Thm_FiniteEnergyPlane_monotoneOn_energy_ratio_of_boundary
-- name    : FiniteEnergyPlane.monotoneOn_energy_ratio_of_boundary
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T15:28:24.644051+00:00
-- url     : https://prove2.me/theorems/797c9d4a-1bc5-5a87-8510-994c4b66ee8c
-- title:
--   Monotone energy ratio for pseudoholomorphic disks at a flat totally real boundary
-- statement:
--   Let $F$ be a real inner product space and $J_0$ a linear map with $J_0^2=-1$ and $\|J_0\|\le b$, $b\ge1$; put $\gamma=1+b^2$ and $g(v,v')=\langle v,v'\rangle+\langle J_0v,J_0v'\rangle$. Let $L\subset F$ be a linear subspace with $\langle J_0a,a'\rangle=0$ for all $a,a'\in L$, and $q\in L$. Let $\Lambda\ge0$, $S>0$ with $\Lambda S\le 1/(4\gamma^2b)$. Let $U\subset\mathbb{C}$ be open, $D$ the closed unit disk, $\mathring D$ the open one, and $u$ a $C^2$ map on $U\cap D$ with:
--   - $\partial_t u=A(z)\partial_s u$ and $\|A(z)-J_0\|\le\Lambda\|u(z)-q\|$ at the points $z\in U\cap\mathring D$ with $\|u(z)-q\|<S$;
--   - $u(z)\in L$ and $\partial_\theta u(z)=Du(z)(iz)\in L$ at the points $z\in U\cap\partial D$ (derivative within $U\cap D$);
--   - the sets $\{z\in U\cap D:\|u(z)-q\|\le\rho\}$ compact for $\rho<S$.
--
--   Let $\varphi$ be a nonincreasing $C^1$ function with values in $[0,1]$, vanishing on $[3/4,\infty)$, with bounded derivative vanishing on $(3/4,\infty)$. Put
--   $$\Phi_s(z)=\mathbf 1_{U\cap D}(z)\,\varphi\big(g(u(z)-q,u(z)-q)/s^2\big)\,g(J_0\partial_s u,\partial_t u).$$
--   Then for $0<s<S$, $\Phi_s$ is integrable and nonnegative on $\mathring D$, and
--   $$s\mapsto e^{2Cs}\,\frac1{s^2}\int_{\mathring D}\Phi_s,\qquad C=(\gamma b+2\gamma^2b)\Lambda,$$
--   is nondecreasing on $(0,S)$.
--
--   Role: the monotone energy ratio centred at a point of a flat totally real boundary condition; the boundary counterpart of `FiniteEnergyPlane.monotoneOn_energy_ratio`.
--
--   **Formalization Note** $C^2$ on $U\cap D$ is `ContDiffOn ℝ 2 u (U ∩ closedBall 0 1)`, the boundary derivative is `fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z)`; $\partial_s u,\partial_t u$ are `fderiv ℝ u z 1`, `fderiv ℝ u z Complex.I`. Integrals and integrability are over `ball 0 1`.
-- source:
--   Standard (monotonicity for pseudoholomorphic curves with Lagrangian boundary); boundary version of FiniteEnergyPlane.monotoneOn_energy_ratio

import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

/-- Monotone energy ratio at a flat totally real boundary. Let `J₀` be a complex structure on a real
inner product space with `‖J₀‖ ≤ b`, `1 ≤ b`, `γ = 1 + b²`, `g(v, v') = ⟪v, v'⟫ + ⟪J₀ v, J₀ v'⟫`, and
let `L` be a linear subspace with `⟪J₀ a, a'⟫ = 0` for `a, a' ∈ L`. Let `q ∈ L`, `Λ ≥ 0`, `S > 0` with
`Λ S ≤ 1 / (4 γ² b)`, `U ⊆ ℂ` open, `D` the closed unit disk, and `u` a `C²` map on `U ∩ D` with
`∂ₜu = A(z) ∂ₛu` and `‖A(z) - J₀‖ ≤ Λ ‖u z - q‖` at the points of `U ∩ D°` where `‖u z - q‖ < S`, with
`u(z) ∈ L` and `∂_θ u(z) ∈ L` at the points `z ∈ U ∩ ∂D` (`∂_θ u(z)` the derivative within `U ∩ D` in
the direction `i z`), and with compact sets `{z ∈ U ∩ D | ‖u z - q‖ ≤ ρ}` for `ρ < S`. Let `φ` be a
nonincreasing `C¹` cutoff in `[0, 1]` vanishing on `[3/4, ∞)` with bounded derivative vanishing on
`(3/4, ∞)`. Put `Φ_s(z) = 1_{U ∩ D}(z) φ(g(u z - q, u z - q) / s²) g(J₀ ∂ₛu, ∂ₜu)`. Then for
`0 < s < S`, `Φ_s` is integrable and nonnegative on `D°`, and `s ↦ e^{2 C s} ∫_{D°} Φ_s / s²` is
nondecreasing on `(0, S)`, where `C = (γ b + 2 γ² b) Λ`. -/
theorem monotoneOn_energy_ratio_of_boundary {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (J₀ : F →L[ℝ] F) (hJ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ F) {b : ℝ} (hb1 : 1 ≤ b)
    (hJb : ‖J₀‖ ≤ b) (L : Submodule ℝ F) (hJL : ∀ a ∈ L, ∀ a' ∈ L, inner ℝ (J₀ a) a' = 0)
    {Λ S : ℝ} (hΛ : 0 ≤ Λ) (hS : 0 < S)
    (hΛS : Λ * S ≤ 1 / (4 * (1 + b ^ 2) ^ 2 * b)) (q : F) (hq : q ∈ L) {U : Set ℂ} {u : ℂ → F}
    (A : ℂ → F →L[ℝ] F) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u (U ∩ closedBall 0 1))
    (hhol : ∀ z ∈ U ∩ ball 0 1, ‖u z - q‖ < S →
      fderiv ℝ u z Complex.I = A z (fderiv ℝ u z 1) ∧ ‖A z - J₀‖ ≤ Λ * ‖u z - q‖)
    (hbd : ∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ L ∧
      fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z) ∈ L)
    (hprop : ∀ ρ, ρ < S → IsCompact {z | z ∈ U ∩ closedBall 0 1 ∧ ‖u z - q‖ ≤ ρ})
    {φ : ℝ → ℝ} (hφc : ContDiff ℝ 1 φ) (hφ0 : ∀ t, 3 / 4 ≤ t → φ t = 0)
    (hφb : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1) (hφd : ∀ t, deriv φ t ≤ 0)
    (hφd0 : ∀ t, 3 / 4 < t → deriv φ t = 0) {Mφ : ℝ} (hMφ : ∀ t, |deriv φ t| ≤ Mφ) :
    (∀ s ∈ Ioo 0 S, IntegrableOn (fun z => (U ∩ closedBall 0 1).indicator (fun z => φ ((s ^ 2)⁻¹ *
          (inner ℝ (u z - q) (u z - q) + inner ℝ (J₀ (u z - q)) (J₀ (u z - q))))) z *
          (inner ℝ (J₀ (fderiv ℝ u z 1)) (fderiv ℝ u z Complex.I) +
          inner ℝ (J₀ (J₀ (fderiv ℝ u z 1))) (J₀ (fderiv ℝ u z Complex.I)))) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (U ∩ closedBall 0 1).indicator (fun z => φ ((s ^ 2)⁻¹ *
          (inner ℝ (u z - q) (u z - q) + inner ℝ (J₀ (u z - q)) (J₀ (u z - q))))) z *
          (inner ℝ (J₀ (fderiv ℝ u z 1)) (fderiv ℝ u z Complex.I) +
          inner ℝ (J₀ (J₀ (fderiv ℝ u z 1))) (J₀ (fderiv ℝ u z Complex.I)))) ∧
    MonotoneOn (fun s => Real.exp (2 * (((1 + b ^ 2) * b + 2 * (1 + b ^ 2) ^ 2 * b) * Λ) * s) *
      (∫ z in ball (0 : ℂ) 1, (U ∩ closedBall 0 1).indicator (fun z => φ ((s ^ 2)⁻¹ *
          (inner ℝ (u z - q) (u z - q) + inner ℝ (J₀ (u z - q)) (J₀ (u z - q))))) z *
          (inner ℝ (J₀ (fderiv ℝ u z 1)) (fderiv ℝ u z Complex.I) +
          inner ℝ (J₀ (J₀ (fderiv ℝ u z 1))) (J₀ (fderiv ℝ u z Complex.I)))) / s ^ 2) (Ioo 0 S) := by
  sorry

end FiniteEnergyPlane
