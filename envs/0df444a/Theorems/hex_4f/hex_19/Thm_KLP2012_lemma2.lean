-- Prove2me | Theorems.hex_4f.hex_19.Thm_KLP2012_lemma2
-- name    : KLP2012.lemma2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T18:36:46.206715+00:00
-- url     : https://prove2.me/theorems/4f19a47b-20a6-57fe-8fe7-e3c37f59ad41
-- title:
--   Lemma 2: completely monotone scale-function decomposition and strict log-convexity
-- statement:
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Fix discount rate $q>0$.Assume the Lévy measure has a completely monotone density on $(0,\infty)$.Let $W=W^{(q)}$ be the $q$-scale function of $X$, and let $\mathbb W^{(q)}$ be the $q$-scale function of $Y_t=X_t-\delta t$. Put $\Phi(q)=\sup\{\lambda\ge0:\psi(\lambda)=q\}$ and $\varphi(q)=\inf\{\lambda\ge0:\psi(\lambda)-\delta\lambda=q\}$. Then $$W^{(q)}(x)=\Phi'(q)e^{\Phi(q)x}-f(x),\quad x>0,$$ where $f$ is nonnegative and completely monotone. Moreover $W^{(q)\prime}$ is strictly log-convex on $(0,\infty)$, tends to infinity at infinity, and has a unique minimum at $a^*$. It is strictly decreasing before $a^*$ and strictly increasing after $a^*$.
-- source:
--   A. E. Kyprianou, R. Loeffen and J.-L. Pérez (2012), Optimal control with absolutely continuous strategies for spectrally negative Lévy processes, Journal of Applied Probability 49(1), 150–166, DOI:10.1239/jap/1331216839. Published paper: https://people.bath.ac.uk/ak257/KLP12.pdf. TeX preprint v1 (13 August 2010): https://arxiv.org/abs/1008.2363. pp. 155.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.lemma2
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hcm : CompletelyMonotoneDensity X)
    (p : ℝ) (hp : IsRoot X.ψ q p) :
    (∃ f : ℝ → ℝ, CompletelyMonotone f ∧
        ∀ x > (0 : ℝ),
          W x = (deriv X.ψ p)⁻¹ * Real.exp (p*x) - f x) ∧
      (∀ x > (0 : ℝ), 0 < deriv W x) ∧
      StrictConvexOn ℝ (Ioi 0) (fun x => Real.log (deriv W x)) ∧
      IsGreatest (aMinimizers W) (aStar W) ∧
      (∀ x y : ℝ, 0 < x → x < y → y ≤ aStar W →
        deriv W y < deriv W x) ∧
      (∀ x y : ℝ, aStar W ≤ x → x < y →
        deriv W x < deriv W y) := by sorry
