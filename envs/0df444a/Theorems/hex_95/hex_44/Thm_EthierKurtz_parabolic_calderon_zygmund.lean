-- Prove2me | Theorems.hex_95.hex_44.Thm_EthierKurtz_parabolic_calderon_zygmund
-- name    : EthierKurtz.parabolic_calderon_zygmund
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:21:32.90794+00:00
-- url     : https://prove2.me/theorems/9544975c-d25d-490a-a11f-2dce0d032538
-- title:
--   Calderón–Zygmund $L^p$ bounds for kernels with parabolic Hörmander conditions
-- statement:
--   Work on $Z=\mathbb R\times\mathbb R^d$ with Lebesgue measure, and for $w_0=(s_0,y_0)\in Z$ and $r>0$ let
--   $$Q(w_0,r)=\{(s,y): |s-s_0|\le r^2,\ \max_i|y_i-y_{0,i}|\le r\}$$
--   be the parabolic box of radius $r$. Fix $1<p<\infty$ and constants $B_1,B_2\ge0$. There is $C$ (depending only on $d,p,B_1,B_2$) such that the following holds.
--
--   Let $K:Z\times Z\to\mathbb R$ be measurable with $\sup_z\int|K(z,w)|\,dw<\infty$ and $\sup_w\int|K(z,w)|\,dz<\infty$, and let $Tf(z)=\int K(z,w)f(w)\,dw$. Assume
--
--   1. ($L^2$ bound) $\|Tf\|_{L^2}\le B_2\|f\|_{L^2}$ for all $f\in L^2(Z)$;
--   2. (Hörmander condition in the second variable) for all $w_0$, $r>0$ and $w\in Q(w_0,r)$,
--   $$\int_{Z\setminus Q(w_0,2r)}|K(z,w)-K(z,w_0)|\,dz\le B_1;$$
--   3. (Hörmander condition in the first variable) for all $z_0$, $r>0$ and $z\in Q(z_0,r)$,
--   $$\int_{Z\setminus Q(z_0,2r)}|K(z,w)-K(z_0,w)|\,dw\le B_1.$$
--
--   Then $\|Tf\|_{L^p}\le C\|f\|_{L^p}$ for all $f\in L^p(Z)$.
--
--   This is the Calderón–Zygmund theorem for the parabolic quasi-metric. The absolute integrability of $K$ is only used to make $T$ well defined; the constant $C$ does not depend on it, which is what allows truncated kernels to be estimated uniformly.
--
--   **Formalization Note** The complement of $Q(w_0,2r)$ is written as $\{4r^2<|s-s_0|\}\cup\{\exists i,\ 2r<|y_i-y_{0,i}|\}$.
-- source:
--   Stein, Harmonic Analysis (Princeton 1993), Chapter I, §§3–5 (Calderón–Zygmund theory on spaces of homogeneous type; Theorem 3 of §5 and Proposition 4 of §5 for the passage to $L^p$), applied to $\mathbb R\times\mathbb R^d$ with parabolic boxes; Stroock–Varadhan, Multidimensional Diffusion Processes (1979), Appendix (parabolic singular integral estimates).

import Mathlib

open MeasureTheory Filter
open scoped NNReal Topology ENNReal

namespace EthierKurtz

theorem parabolic_calderon_zygmund (d : ℕ) (p : ℝ) (hp : 1 < p) (B₁ B₂ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry K) →
      (∃ B₀ : ℝ≥0∞, B₀ ≠ ∞ ∧ (∀ z, ∫⁻ w, ‖K z w‖ₑ ≤ B₀) ∧ ∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀) →
      (∀ (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
        ∀ w : ℝ × EuclideanSpace ℝ (Fin d),
          |w.1 - w₀.1| ≤ r ^ 2 → (∀ i, |w.2 i - w₀.2 i| ≤ r) →
          ∫⁻ z in {z : ℝ × EuclideanSpace ℝ (Fin d) |
              4 * r ^ 2 < |z.1 - w₀.1| ∨ ∃ i, 2 * r < |z.2 i - w₀.2 i|},
            ‖K z w - K z w₀‖ₑ ≤ B₁) →
      (∀ (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
        ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
          |z.1 - z₀.1| ≤ r ^ 2 → (∀ i, |z.2 i - z₀.2 i| ≤ r) →
          ∫⁻ w in {w : ℝ × EuclideanSpace ℝ (Fin d) |
              4 * r ^ 2 < |w.1 - z₀.1| ∨ ∃ i, 2 * r < |w.2 i - z₀.2 i|},
            ‖K z w - K z₀ w‖ₑ ≤ B₁) →
      (∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 volume →
        eLpNorm (fun z => ∫ w, K z w * f w) 2 volume ≤ B₂ * eLpNorm f 2 volume) →
      ∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (fun z => ∫ w, K z w * f w) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume := by sorry

end EthierKurtz
