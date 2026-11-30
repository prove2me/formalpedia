-- Prove2me | Theorems.hex_4a.hex_1a.Thm_Loeffen2009_erlang_example
-- name    : Loeffen2009.erlang_example
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T23:11:03.377389+00:00
-- url     : https://prove2.me/theorems/4a1a2124-559d-5a37-979e-7c6ca5a0dda7
-- title:
--   Example 2: Erlang-two claims, nonoptimality and optimality
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Assume the filtration is right-continuous and complete at time zero. Let $q=1/10$, $\sigma=0$ and $\psi(\theta)=(107/5)\theta-10+10/(1+\theta)^2$ for $\theta\ge0$. Let $W$ be its $q$-scale function. Suppose the cubic $P(\theta)=((107/5)\theta-10-q)(1+\theta)^2+10$ factors as $(107/5)\prod_{i=1}^3(\theta-r_i)$ with distinct real roots. Then for $x\ge0$, $$W(x)=\sum_{i=1}^3\frac{(1+r_i)^2e^{r_i x}}{(107/5)\prod_{j\ne i}(r_i-r_j)}.$$ For $\beta=3/200$, the unique minimiser $(a,b)$ satisfies $a=0$, $3/10<b<1/3$, and $v_{a,b}(6)<v_{8,12}(6)$. No two-threshold pair is optimal for this cost. For $\beta=1/5$, there is a unique minimiser $(a,b)$ with $5<a<7$, $14<b<16$ and $W'$ nondecreasing on $[b,\infty)$; this pair is optimal.
-- source:
--   R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf, manuscript pp. 16–18. Rational intervals are derived numerical certification targets. The distinct-root factorisation gives the explicit partial fractions.

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2009.erlang_example
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hq' : q = 1/10) (hσ : X.σ = 0)
    (hψ : ∀ θ : ℝ, 0 ≤ θ →
      X.ψ θ = (107/5)*θ-10+10/(1+θ)^2)
    (r : Fin 3 → ℝ) (hr : Function.Injective r)
    (hfactor : ∀ θ : ℝ,
      ((107/5)*θ-10-q)*(1+θ)^2+10 =
        (107/5)*∏ i, (θ-r i)) :
    (∀ x : ℝ, 0 ≤ x → W x =
        ∑ i : Fin 3, (1+r i)^2 /
          ((107/5)*∏ j ∈ Finset.univ.erase i, (r i-r j)) * Real.exp (r i*x)) ∧
      (∃ p : ℝ × ℝ, Loeffen2009.minimisers W (3/200) = {p} ∧
        p.1 = 0 ∧ p.2 ∈ Ioo (3/10 : ℝ) (1/3) ∧
        Loeffen2009.analyticValue W (3/200) p.1 p.2 6 <
          Loeffen2009.analyticValue W (3/200) 8 12 6 ∧
        ¬ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ Loeffen2009.optimal X q (3/200) (a,b)) ∧
      (∃ p : ℝ × ℝ, Loeffen2009.minimisers W (1/5) = {p} ∧
        p.1 ∈ Ioo (5 : ℝ) 7 ∧ p.2 ∈ Ioo (14 : ℝ) 16 ∧
        MonotoneOn (deriv W) (Ici p.2) ∧ Loeffen2009.optimal X q (1/5) p) := by sorry
