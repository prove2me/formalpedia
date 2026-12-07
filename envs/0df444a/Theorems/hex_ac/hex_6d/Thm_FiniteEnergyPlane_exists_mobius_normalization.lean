-- Prove2me | Theorems.hex_ac.hex_6d.Thm_FiniteEnergyPlane_exists_mobius_normalization
-- name    : FiniteEnergyPlane.exists_mobius_normalization
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:08:39.942085+00:00
-- url     : https://prove2.me/theorems/ac6d473a-ba95-57a9-b122-7cb215db1284
-- title:
--   Normalizing maps C¹-close to a C² map of the disk by disk automorphisms
-- statement:
--   Let $E$ be a real normed space, $\bar D\subset\mathbb{C}$ the closed unit disk, and for maps $w,w'$ that are $C^1$ on the closed unit disk $\bar D$ let
--   $$d_1(w,w')=\sup_{z\in\bar D}\max\big(|w(z)-w'(z)|,\ \|Dw(z)-Dw'(z)\|\big),$$
--   with derivatives taken within $\bar D$. Let $u:\mathbb{C}\to E$ be $C^2$ on $\bar D$, and let $\ell_0,\ell_1,\ell_2$ be real linear functionals on maps $\mathbb{C}\to E$ with $|\ell_i(f)|\le C\sup_{\bar D}|f|$, such that the $3\times 3$ matrix $\big(\ell_i(Du\cdot X_j)\big)_{i,j}$ is invertible, where $X_0(z)=1-z^2$, $X_1(z)=i(1+z^2)$, $X_2(z)=iz$. For $a\in\mathbb{C}$, $\alpha\in\mathbb{R}$ put $\varphi_{a,\alpha}(z)=e^{i\alpha}(z-a)/(1-\bar a z)$.
--
--   Then for every $0<\eta<1$ there are $\delta>0$ and functions $w\mapsto a(w)\in\mathbb{C}$, $w\mapsto\alpha(w)\in\mathbb{R}$ such that for every $w$ that is $C^1$ on $\bar D$ with $d_1(w,u)\le\delta$, writing $\hat w=w\circ\varphi_{a(w),\alpha(w)}$:
--   1. $|a(w)|<\eta$ and $|\alpha(w)|<\eta$;
--   2. $\ell_i(\hat w)=\ell_i(u)$ for $i=0,1,2$;
--   3. $d_1(\hat w,u)\le\eta$;
--   4. for every $\varepsilon>0$ there is $\sigma>0$ such that $\sup_{\bar D}|\hat w'-\hat w|\le\varepsilon$ for every $w'$ that is $C^1$ on $\bar D$ with $d_1(w',u)\le\delta$ and $d_1(w',w)\le\sigma$.
--
--   Role: a slice for the action of the automorphisms of the disk on maps near $u$, used in `FiniteEnergyPlane.exists_imageCoordinate_of_isEmbeddedHoloDisk`.
--
--   **Formalization Note** The functionals are `ℓ : Fin 3 → (ℂ → E) →ₗ[ℝ] ℝ` with the bound `∀ i f b, (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b`; the invertibility is `det ≠ 0` of `Matrix.of fun i j => ℓ i (fun z => fderivWithin ℝ u (closedBall 0 1) z (X j z))`, with the $X_j$ listed as a vector. $C^1$ and $C^2$ on $\bar D$ are `ContDiffOn ℝ 1` and `ContDiffOn ℝ 2` on `closedBall 0 1`; $d_1(w,u)\le\delta$ is written pointwise with `fderivWithin ℝ · (closedBall 0 1)`. $\bar a$ is `(starRingEnd ℂ) a`.
-- source:
--   Elementary real analysis

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Normalizing maps near a given one by automorphisms of the unit disk. Let `u : ℂ → E` be `C²` on the
closed unit disk `D̄` and let `ℓ₀, ℓ₁, ℓ₂` be linear functionals on maps `ℂ → E` that are bounded by the
supremum norm on `D̄`, such that the `3 × 3` matrix `ℓᵢ (Du · Xⱼ)` is invertible, where
`X₀ = 1 - z²`, `X₁ = i (1 + z²)`, `X₂ = i z` and `Du` is the derivative within `D̄`. Write
`φ_{a,α}(z) = e^{iα} (z - a) / (1 - ā z)`. Then for every `0 < η < 1` there are `δ > 0` and functions
`a`, `α` on maps such that for every `w` that is `C¹` on `D̄` and `δ`-close to `u` in `C¹(D̄)`:
`|a w| < η`, `|α w| < η`, `ℓᵢ (w ∘ φ_{a w, α w}) = ℓᵢ u` for `i = 0, 1, 2`, `w ∘ φ_{a w, α w}` is
`η`-close to `u` in `C¹(D̄)`, and `w ∘ φ_{a w, α w}` depends continuously on `w`: uniformly on `D̄`,
for the `C¹(D̄)` distance, among such maps. -/
theorem exists_mobius_normalization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℂ → E) (hu : ContDiffOn ℝ 2 u (closedBall 0 1)) (ℓ : Fin 3 → (ℂ → E) →ₗ[ℝ] ℝ) (C : ℝ)
    (hℓ : ∀ i (f : ℂ → E) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b)
    (hdet : (Matrix.of fun i j : Fin 3 => ℓ i (fun z => fderivWithin ℝ u (closedBall 0 1) z
      (![fun z => 1 - z ^ 2, fun z => Complex.I * (1 + z ^ 2), fun z => Complex.I * z] j z))).det ≠ 0)
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ (δ : ℝ) (a : (ℂ → E) → ℂ) (α : (ℂ → E) → ℝ), 0 < δ ∧
      (∀ w : ℂ → E, ContDiffOn ℝ 1 w (closedBall 0 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        ‖a w‖ < η ∧ |α w| < η ∧
        (∀ i, ℓ i (fun z => w (Complex.exp (α w * Complex.I) *
          ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))) = ℓ i u) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          ‖w (Complex.exp (α w * Complex.I) * ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z))) -
              u z‖ ≤ η ∧
            ‖fderivWithin ℝ (fun z => w (Complex.exp (α w * Complex.I) *
                ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))) (closedBall 0 1) z -
              fderivWithin ℝ u (closedBall 0 1) z‖ ≤ η) ∧
        ∀ ε > 0, ∃ σ > 0, ∀ w' : ℂ → E, ContDiffOn ℝ 1 w' (closedBall 0 1) →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - w z‖ ≤ σ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ w (closedBall 0 1) z‖ ≤ σ) →
          ∀ z ∈ closedBall (0 : ℂ) 1,
            ‖w' (Complex.exp (α w' * Complex.I) * ((z - a w') / (1 - (starRingEnd ℂ) (a w') * z))) -
              w (Complex.exp (α w * Complex.I) * ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))‖ ≤
              ε) := by
  sorry

end FiniteEnergyPlane
