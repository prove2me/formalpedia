-- Prove2me | Theorems.hex_ab.hex_8f.Thm_Loeffen2009_stable_example
-- name    : Loeffen2009.stable_example
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T23:10:51.129127+00:00
-- url     : https://prove2.me/theorems/ab8f3990-2bae-4829-a1be-b5c0444582c6
-- title:
--   Example 1: stable scale function and optimal thresholds
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Assume the filtration is right-continuous and complete at time zero. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Let $1<\alpha<2$ and $\psi(\theta)=\theta^\alpha$ for $\theta\ge0$. The density of negative jump magnitudes is $\alpha(\alpha-1)z^{-1-\alpha}/\Gamma(2-\alpha)$ for $z>0$. For $x\ge0$, $$W(x)=\sum_{n=0}^\infty\frac{q^n x^{\alpha(n+1)-1}}{\Gamma(\alpha(n+1))}.$$ The right-hand scale derivative at zero is infinite. There exists a unique minimising pair $(a,b)$ with $a>0$ and $b>a+\beta$, and it is optimal. For $\alpha=3/2$, $q=1/10$, $\beta=1$, the pair satisfies $2/5<a<1/2$ and $24/5<b<5$.
-- source:
--   R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf, manuscript pp. 15–16. The series is the paper's Mittag–Leffler derivative formula. The rational enclosures are derived certification targets for its approximate example.

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2009.stable_example
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (α : ℝ) (hα : 1 < α ∧ α < 2)
    (hψ : ∀ θ : ℝ, 0 ≤ θ → X.ψ θ = Real.rpow θ α) :
    X.ν = volume.withDensity (fun z : ℝ => if z < 0 then
        ENNReal.ofReal (α*(α-1)/Real.Gamma (2-α)*Real.rpow (-z) (-1-α)) else 0) ∧
      (∀ x : ℝ, 0 ≤ x → W x = ∑' n : ℕ,
        q^n * Real.rpow x (α*((n : ℝ)+1)-1) /
          Real.Gamma (α*((n : ℝ)+1))) ∧
      scaleDeriv W 0 = ⊤ ∧
      ∃ p : ℝ × ℝ, Loeffen2009.minimisers W β = {p} ∧
        0 < p.1 ∧ p.1+β < p.2 ∧ Loeffen2009.optimal X q β p ∧
        ((α = 3/2 ∧ q = 1/10 ∧ β = 1) →
          p.1 ∈ Ioo (2/5 : ℝ) (1/2) ∧ p.2 ∈ Ioo (24/5 : ℝ) 5) := by sorry
