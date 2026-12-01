-- Prove2me | Theorems.hex_c1.hex_97.Thm_KLP2012_lemma4
-- name    : KLP2012.lemma4
-- status  : Open
-- author  : @WillR
-- created : 2026-11-30T18:40:50.262033+00:00
-- url     : https://prove2.me/theorems/c19725be-5024-5881-8dd3-bfc279253092
-- title:
--   Lemma 4: stochastic verification lemma for rate-constrained dividends
-- statement:
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.A dividend strategy is an adapted, left-continuous, nonnegative, nondecreasing cumulative process $L$. In this problem it is absolutely continuous, $L_t=\int_0^t\ell_s\,ds$, with a rate satisfying $0\le\ell_s\le\delta$. The controlled reserve is $U_t=x+X_t-L_t$, and ruin is $\sigma^\pi=\inf\{t>0:U_t<0\}$. Its value is $v_\pi(x)=\mathbb E_x[\int_0^{\sigma^\pi}e^{-qt}\ell_t\,dt]$. The optimal value is the supremum over this rate-constrained class.The generator is $$\Gamma f(x)=\gamma f'(x)+\frac{\sigma^2}{2}f''(x)+\int_{(0,\infty)}[f(x-z)-f(x)+f'(x)z{\bf1}_{\{0<z\le1\}}]\,\nu(dz).$$ A function is sufficiently smooth when it is $C^1(0,\infty)$ for bounded variation $X$ and $C^2(0,\infty)$ for unbounded variation $X$. Suppose an admissible policy family has value function $v$, which is sufficiently smooth on $(0,\infty)$ and right-continuous at zero. If for every $x>0$ $$\sup_{0\le r\le\delta}\{\Gamma v(x)-qv(x)-rv'(x)+r\}\le0,$$ then $v(x)=v^*(x)$ for all $x\ge0$, and the policy family is optimal.
-- source:
--   A. E. Kyprianou, R. Loeffen and J.-L. Pérez (2012), Optimal control with absolutely continuous strategies for spectrally negative Lévy processes, Journal of Applied Probability 49(1), 150–166, DOI:10.1239/jap/1331216839. Published paper: https://people.bath.ac.uk/ak257/KLP12.pdf. TeX preprint v1 (13 August 2010): https://arxiv.org/abs/1008.2363. pp. 157–158.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.lemma4
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (ell : ℝ → ℝ≥0 → Ω → ℝ) (hEll : AdmissibleRateFamily X δ ell)
    (v : ℝ → ℝ) (hvalue : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (ell x) = v x)
    (hsmooth : SufficientlySmooth X v)
    (hzero : ContinuousWithinAt v (Ici 0) 0)
    (hHJB : generatorHJB X q δ v) :
    ∀ x ≥ (0 : ℝ), v x = optimalValue X q δ x := by sorry
