-- Prove2me | Theorems.hex_83.hex_8d.Thm_Loeffen2008_Full_main_results
-- name    : Loeffen2008.Full.main_results
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:00:28.166501+00:00
-- url     : https://prove2.me/theorems/838df7f5-591a-486e-b5c6-fc7d47f9775d
-- title:
--   Complete mathematical results and examples of Loeffen (2008)
-- statement:
--   The following eight assertions hold independently, with the hypotheses in each assertion applying only to that assertion.
--
--   **Proposition 1: value of a barrier strategy.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Assume $W\in C^1(0,\infty)$. For each barrier $a\geq0$ and initial reserve $x\geq0$, the barrier strategy $\pi_a$ is admissible, and its expected discounted dividends before ruin are
--   $$v_{\pi_a}(x)=\begin{cases}W(x)/d(a),&0\leq x\leq a,\\ x-a+W(a)/d(a),&x>a,\end{cases}$$
--   where $d(a)=W'(a)$ for $a>0$ and $d(0)=\liminf_{y\downarrow0}W'(y)$. The quotient by an infinite derivative is interpreted as zero, with the remaining quotient conventions given by the barrier-value definition.
--
--   **Lemma 4: verification lemma.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$. For each initial reserve $x\geq0$, let $\pi_x$ be an admissible strategy with finite nonnegative expected discounted dividend value $v(x)$. Extend $v$ by zero on $(-\infty,0)$. Assume $v$ is continuous on $[0,\infty)$. Suppose that $v\in C^1(0,\infty)$ and, if $X$ has unbounded variation, $v\in C^2(0,\infty)$. Assume that the jump integral defining the generator $\Gamma v$ is integrable at each $x>0$ and that
--   $$\max\{(\Gamma-q)v(x),1-v'(x)\}\leq0,\qquad x>0.$$
--   Then $v_*(x)=v(x)$ for every $x\in\mathbb R$, where $v_*$ denotes the supremum of expected discounted dividends over admissible strategies.
--
--   **Lemma 5: generator criterion at the last minimiser.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Suppose that $W\in C^1(0,\infty)$ and, if $X$ has unbounded variation, $W\in C^2(0,\infty)$. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$. Set
--   $$S=\{a\geq0:d(a)\leq d(x)\text{ for every }x\geq0\},\qquad a^*=\sup S.$$
--   Then $S$ has greatest element $a^*$. If the jump integral defining $\Gamma v_{a^*}$ is integrable for every $x>a^*$ and
--   $$(\Gamma-q)v_{a^*}(x)\leq0,\qquad x>a^*,$$
--   then for every initial reserve $x\geq0$, the barrier strategy $\pi_{a^*}$ is admissible and its expected discounted dividend value satisfies
--   $$v_{\pi_{a^*}}(x)=v_{a^*}(x)=v_*(x),$$
--   where $v_{a^*}$ is the scale-function barrier value and $v_*$ is the supremum over all admissible strategies.
--
--   **Theorem 2: barrier optimality from eventual monotonicity.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Suppose that $W\in C^1(0,\infty)$ and, if $X$ has unbounded variation, $W\in C^2(0,\infty)$. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$. Set
--   $$S=\{a\geq0:d(a)\leq d(x)\text{ for every }x\geq0\},\qquad a^*=\sup S.$$
--   Then $S$ has greatest element $a^*$. If $d$ is nondecreasing on $[a^*,\infty)$, the barrier at $a^*$ is optimal. For every initial reserve $x\geq0$, the barrier strategy $\pi_{a^*}$ is admissible and its expected discounted dividend value satisfies
--   $$v_{\pi_{a^*}}(x)=v_{a^*}(x)=v_*(x),$$
--   where $v_{a^*}$ is the scale-function barrier value and $v_*$ is the supremum over all admissible strategies.
--
--   **Theorem 3: complete monotonicity and barrier optimality.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Suppose that the Lévy measure of the negative jump magnitudes has density $\mu\in C^\infty(0,\infty)$ satisfying
--   $$(-1)^n\mu^{(n)}(z)\geq0,\qquad z>0,\quad n=0,1,2,\ldots.$$
--    Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$. Set
--   $$S=\{a\geq0:d(a)\leq d(x)\text{ for every }x\geq0\},\qquad a^*=\sup S.$$
--   The set $S$ has greatest element $a^*$. The scale function belongs to $C^\infty(0,\infty)$, its derivative is strictly convex on $(0,\infty)$, and $d$ is nondecreasing on $[a^*,\infty)$. For every initial reserve $x\geq0$, the barrier strategy $\pi_{a^*}$ is admissible and its expected discounted dividend value satisfies
--   $$v_{\pi_{a^*}}(x)=v_{a^*}(x)=v_*(x),$$
--   where $v_{a^*}$ is the scale-function barrier value and $v_*$ is the supremum over all admissible strategies.
--
--   **Section 6: completely monotone example densities.**
--
--   Each of the following functions of $x>0$ belongs to $C^\infty(0,\infty)$ and is completely monotone, meaning that $(-1)^nf^{(n)}(x)\geq0$ for every integer $n\geq0$ and every $x>0$.
--
--   1. Stable density: $f(x)=\lambda x^{-1-\alpha}$, where $\lambda>0$ and $0<\alpha<2$.
--   2. Tempered stable density: $f(x)=\lambda x^{-1-\alpha}e^{-\beta x}$, where $\lambda,\beta>0$ and $-1\leq\alpha<2$.
--   3. Weibull density: $f(x)=crx^{r-1}e^{-cx^r}$, where $c>0$ and $0<r<1$.
--   4. Pareto density: $f(x)=\alpha(1+x)^{-\alpha-1}$, where $\alpha>0$.
--   5. Hyperexponential density: $f(x)=\sum_{j=1}^m A_j\beta_j e^{-\beta_j x}$, where $m$ is a nonnegative integer, $A_j,\beta_j>0$ and $\sum_{j=1}^m A_j=1$.
--
--   **Section 6: Erlang-2 perturbed risk model scale formula.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Suppose its Laplace exponent is
--   $$\psi(u)=cu-\lambda+\frac{\lambda\alpha^2}{(\alpha+u)^2}+\frac{\sigma^2u^2}{2},\qquad u\geq0,$$
--   where $c\in\mathbb R$ and $\lambda,\alpha,\sigma>0$. Assume that the quartic polynomial
--   $$P(u)=\left(cu-\lambda-q+\frac{\sigma^2u^2}{2}\right)(\alpha+u)^2+\lambda\alpha^2$$
--   has four distinct complex roots $\theta_1,\ldots,\theta_4$, with $P(u)=(\sigma^2/2)\prod_{j=1}^4(u-\theta_j)$ for all complex $u$. Then for every $x\geq0$,
--   $$W^{(q)}(x)=\operatorname{Re}\left(\sum_{j=1}^4\frac{(\alpha+\theta_j)^2e^{\theta_j x}}{(\sigma^2/2)\prod_{k\ne j}(\theta_j-\theta_k)}\right).$$
--
--   **Section 6: rigorous certificates for the two illustrated Erlang cases.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Take $q=1/10$, Gaussian coefficient $\sigma\in\{7/5,2\}$ and Laplace exponent
--   $$\psi(u)=\frac{107}{5}u-10+\frac{10}{(1+u)^2}+\frac{\sigma^2u^2}{2},\qquad u\geq0.$$
--    Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$. Set
--   $$S=\{a\geq0:d(a)\leq d(x)\text{ for every }x\geq0\},\qquad a^*=\sup S.$$
--   Then $S$ has greatest element $a^*$, with the following properties.
--
--   1. If $\sigma=7/5$, then $3/10<a^*<1/2$. The function $d$ is not nondecreasing on $[a^*,\infty)$, and there exists $x>a^*$ at which the jump integral of $\Gamma v_{a^*}$ is integrable and
--   $$(\Gamma-q)v_{a^*}(x)>0.$$
--   2. If $\sigma=2$, then $10<a^*<11$ and $d$ is nondecreasing on $[a^*,\infty)$.
-- source:
--   Original derived conjunction of Proposition 1, Theorems 2 and 3, Lemmas 4 and 5, and the three Section 6 example targets from Loeffen (2008), reprint pp. 4–11, https://arxiv.org/pdf/0811.1862.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.main_results :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)),
      ∀ a x : ℝ, 0 ≤ a → 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (D : ℝ → ℝ≥0 → Ω → ℝ) (v : ℝ → ℝ)
    (hadm : ∀ x : ℝ, 0 ≤ x → IsAdmissible X x (D x))
    (hvalue : ∀ x : ℝ, 0 ≤ x → 0 ≤ v x ∧
      dividendValue X q x (D x) = ENNReal.ofReal (v x))
    (hzero : ∀ x < (0 : ℝ), v x = 0)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0))
    (hreg2 : ¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0))
    (hHJB : ∀ x > (0 : ℝ), X.GeneratorIntegrable v x ∧
      max (X.generator v x - q * v x) (1 - deriv v x) ≤ 0),
      ∀ x : ℝ, valueFunction X q x = ENNReal.ofReal (v x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0)))),
      let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧
      ((∀ x : ℝ, a < x → X.GeneratorIntegrable (barrierValue W a) x ∧
        X.generator (barrierValue W a) x - q * barrierValue W a x ≤ 0) →
        (∀ x : ℝ, 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
      valueFunction X q x = dividendValue X q x (barrierStrategy X x a)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W),
      let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    ((ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0)))) →
      IsGreatest S a ∧ (MonotoneOn (scaleDeriv W) (Ici a) → (∀ x : ℝ, 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
      valueFunction X q x = dividendValue X q x (barrierStrategy X x a)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (μ : ℝ → ℝ) (hμ : ContDiffOn ℝ ⊤ μ (Ioi 0))
    (hcm : ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n μ (Ioi 0) x)
    (hdensity : X.ν = volume.withDensity
      (fun z : ℝ => if z < 0 then ENNReal.ofReal (μ (-z)) else 0)),
      let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧ ContDiffOn ℝ ⊤ W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi 0) (deriv W) ∧
      MonotoneOn (scaleDeriv W) (Ici a) ∧
      (∀ x : ℝ, 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
      valueFunction X q x = dividendValue X q x (barrierStrategy X x a))) ∧
  ((∀ l α : ℝ, 0 < l → 0 < α → α < 2 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) x)) ∧
    (∀ l α β : ℝ, 0 < l → 0 < β → -1 ≤ α → α < 2 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) x)) ∧
    (∀ c r : ℝ, 0 < c → 0 < r → r < 1 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) x)) ∧
    (∀ α : ℝ, 0 < α →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => α*Real.rpow (1+x) (-α-1)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => α*Real.rpow (1+x) (-α-1)) (Ioi 0) x)) ∧
    (∀ (m : ℕ) (A β : Fin m → ℝ), (∀ j, 0 < A j ∧ 0 < β j) →
      (∑ j, A j) = 1 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => ∑ j, A j * β j * Real.exp (-β j*x)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => ∑ j, A j * β j * Real.exp (-β j*x)) (Ioi 0) x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (c l α σ : ℝ) (hl : 0 < l) (hα : 0 < α) (hσ : 0 < σ)
    (hψ : ∀ u : ℝ, 0 ≤ u →
      X.ψ u = c*u-l+l*α^2/(α+u)^2+σ^2*u^2/2)
    (θ : Fin 4 → ℂ) (hdist : Function.Injective θ)
    (hfactor : ∀ u : ℂ,
      ((c:ℂ)*u-(l:ℂ)-(q:ℂ)+(σ:ℂ)^2*u^2/2)*((α:ℂ)+u)^2 +
        (l:ℂ)*(α:ℂ)^2 =
      (σ:ℂ)^2/2 * ∏ j, (u-θ j)),
      ∀ x : ℝ, 0 ≤ x →
      W x = (∑ j : Fin 4,
        ((α:ℂ)+θ j)^2 /
          ((σ:ℂ)^2/2 * ∏ k ∈ Finset.univ.erase j, (θ j-θ k)) *
          Complex.exp (θ j*(x:ℂ))).re) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hdiscount : q = 1/10) (s : ℝ) (hs : X.σ = s)
    (hcases : s = 7/5 ∨ s = 2)
    (hψ : ∀ u : ℝ, 0 ≤ u →
      X.ψ u = (107/5)*u-10+10/(1+u)^2+s^2*u^2/2),
      let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧
    (s = 7/5 → a ∈ Ioo (3/10 : ℝ) (1/2) ∧
      ¬ MonotoneOn (scaleDeriv W) (Ici a) ∧
      ∃ x : ℝ, a < x ∧ X.GeneratorIntegrable (barrierValue W a) x ∧
        0 < X.generator (barrierValue W a) x - q * barrierValue W a x) ∧
    (s = 2 → a ∈ Ioo (10 : ℝ) 11 ∧ MonotoneOn (scaleDeriv W) (Ici a))) := by sorry
