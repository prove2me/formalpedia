-- Prove2me | Theorems.hex_8b.hex_99.Thm_KLP2012_main_results
-- name    : KLP2012.main_results
-- status  : Open
-- author  : @WillR
-- created : 2026-11-30T18:45:21.486351+00:00
-- url     : https://prove2.me/theorems/8b999c6e-fda6-5b17-8caf-7e9407d05b48
-- title:
--   Complete results of Kyprianou, Loeffen and Pérez (2012)
-- statement:
--   The following eleven independently quantified assertions formalise all the numbered results, the scale-function valuation identity, and the worked counterexample in the published paper.
--
--   **Lemma 1: scale-function values and right derivatives at the origin.**
--
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$. For every $q\ge0$, as $x\downarrow0$, $$W^{(q)}(0+)=\begin{cases}1/c,&\sigma=0\text{ and }\int_0^1z\nu(dz)<\infty,\\0,&\text{otherwise,}\end{cases}$$ and $$W^{(q)\prime}(0+)=\begin{cases}2/\sigma^2,&\sigma>0,\\(\nu(0,\infty)+q)/c^2,&\sigma=0,\ \nu(0,\infty)<\infty,\\+\infty,&\text{otherwise.}\end{cases}$$
--
--   **Lemma 2: completely monotone scale-function decomposition and strict log-convexity.**
--
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Fix discount rate $q>0$.Assume the Lévy measure has a completely monotone density on $(0,\infty)$.Let $W=W^{(q)}$ be the $q$-scale function of $X$, and let $\mathbb W^{(q)}$ be the $q$-scale function of $Y_t=X_t-\delta t$. Put $\Phi(q)=\sup\{\lambda\ge0:\psi(\lambda)=q\}$ and $\varphi(q)=\inf\{\lambda\ge0:\psi(\lambda)-\delta\lambda=q\}$. Then $$W^{(q)}(x)=\Phi'(q)e^{\Phi(q)x}-f(x),\quad x>0,$$ where $f$ is nonnegative and completely monotone. Moreover $W^{(q)\prime}$ is strictly log-convex on $(0,\infty)$, tends to infinity at infinity, and has a unique minimum at $a^*$. It is strictly decreasing before $a^*$ and strictly increasing after $a^*$.
--
--   **Equation (8) and (10): scale-function value of a refraction strategy.**
--
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.Let $W=W^{(q)}$ be the $q$-scale function of $X$, and let $\mathbb W^{(q)}$ be the $q$-scale function of $Y_t=X_t-\delta t$. Put $\Phi(q)=\sup\{\lambda\ge0:\psi(\lambda)=q\}$ and $\varphi(q)=\inf\{\lambda\ge0:\psi(\lambda)-\delta\lambda=q\}$.For threshold $b\ge0$, the refraction strategy pays at rate $\delta$ when its controlled reserve is above $b$ and zero when it is at or below $b$. Its reserve solves $dU_t=dX_t-\delta{\bf1}_{\{U_t>b\}}dt$. The existence and uniqueness of this strong solution under the standing condition is established in Kyprianou and Loeffen (2010), *Refracted Lévy processes*.Define $$h(b)=\varphi(q)e^{\varphi(q)b}\int_b^\infty e^{-\varphi(q)y}W^{(q)\prime}(y)\,dy=\varphi(q)\int_0^\infty e^{-\varphi(q)u}W^{(q)\prime}(u+b)\,du.$$ The value of refraction at level $b$ is $$v_b(x)=-\delta\int_0^{x-b}\mathbb W^{(q)}(y)\,dy+\frac{W^{(q)}(x)+\delta\int_b^x\mathbb W^{(q)}(x-y)W^{(q)\prime}(y)\,dy}{h(b)},\quad x\ge0,$$ and $v_b(x)=W^{(q)}(x)/h(b)$ for $x\le b$.
--
--   **Lemma 3: unique optimal threshold and its positivity criterion.**
--
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.Assume the Lévy measure has a completely monotone density on $(0,\infty)$.Let $W=W^{(q)}$ be the $q$-scale function of $X$, and let $\mathbb W^{(q)}$ be the $q$-scale function of $Y_t=X_t-\delta t$. Put $\Phi(q)=\sup\{\lambda\ge0:\psi(\lambda)=q\}$ and $\varphi(q)=\inf\{\lambda\ge0:\psi(\lambda)-\delta\lambda=q\}$.Set $a^*=\sup\{a\ge0:W^{(q)\prime}(a)\le W^{(q)\prime}(x)\text{ for every }x\ge0\}$, interpreting $W^{(q)\prime}(0)$ as its right derivative. Set $b^*=\sup\{b\ge0:h(b)\le h(x)\text{ for every }x\ge0\}$, the largest global minimiser of $h$. The function $h$ is continuously differentiable and $$h'(b)=\varphi(q)(h(b)-W^{(q)\prime}(b)).$$ It has a unique global minimiser $b^*\in[0,a^*)$. For $b<b^*$, $h(b)<W^{(q)\prime}(b)$; for $b>b^*$, $h(b)>W^{(q)\prime}(b)$. If $b^*>0$, then $h(b^*)=W^{(q)\prime}(b^*)$. Further, $b^*>0$ if and only if at least one of: (i) $\sigma>0$ and $\varphi(q)<2\delta/\sigma^2$; (ii) $\sigma=0$, finite jump activity, and $\varphi(q)<\delta(\nu(0,\infty)+q)/(c(c-\delta))$; or (iii) $\sigma=0$ and infinite jump activity.
--
--   **Lemma 4: stochastic verification lemma for rate-constrained dividends.**
--
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.A dividend strategy is an adapted, left-continuous, nonnegative, nondecreasing cumulative process $L$. In this problem it is absolutely continuous, $L_t=\int_0^t\ell_s\,ds$, with a rate satisfying $0\le\ell_s\le\delta$. The controlled reserve is $U_t=x+X_t-L_t$, and ruin is $\sigma^\pi=\inf\{t>0:U_t<0\}$. Its value is $v_\pi(x)=\mathbb E_x[\int_0^{\sigma^\pi}e^{-qt}\ell_t\,dt]$. The optimal value is the supremum over this rate-constrained class.The generator is $$\Gamma f(x)=\gamma f'(x)+\frac{\sigma^2}{2}f''(x)+\int_{(0,\infty)}[f(x-z)-f(x)+f'(x)z{\bf1}_{\{0<z\le1\}}]\,\nu(dz).$$ A function is sufficiently smooth when it is $C^1(0,\infty)$ for bounded variation $X$ and $C^2(0,\infty)$ for unbounded variation $X$. Suppose an admissible policy family has value function $v$, which is sufficiently smooth on $(0,\infty)$ and right-continuous at zero. If for every $x>0$ $$\sup_{0\le r\le\delta}\{\Gamma v(x)-qv(x)-rv'(x)+r\}\le0,$$ then $v(x)=v^*(x)$ for all $x\ge0$, and the policy family is optimal.
--
--   **Lemma 5: sufficient smoothness of the candidate refraction value.**
--
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.Assume the Lévy measure has a completely monotone density on $(0,\infty)$.Let $W=W^{(q)}$ be the $q$-scale function of $X$, and let $\mathbb W^{(q)}$ be the $q$-scale function of $Y_t=X_t-\delta t$. Put $\Phi(q)=\sup\{\lambda\ge0:\psi(\lambda)=q\}$ and $\varphi(q)=\inf\{\lambda\ge0:\psi(\lambda)-\delta\lambda=q\}$.Define $$h(b)=\varphi(q)e^{\varphi(q)b}\int_b^\infty e^{-\varphi(q)y}W^{(q)\prime}(y)\,dy=\varphi(q)\int_0^\infty e^{-\varphi(q)u}W^{(q)\prime}(u+b)\,du.$$ The value of refraction at level $b$ is $$v_b(x)=-\delta\int_0^{x-b}\mathbb W^{(q)}(y)\,dy+\frac{W^{(q)}(x)+\delta\int_b^x\mathbb W^{(q)}(x-y)W^{(q)\prime}(y)\,dy}{h(b)},\quad x\ge0,$$ and $v_b(x)=W^{(q)}(x)/h(b)$ for $x\le b$.The generator is $$\Gamma f(x)=\gamma f'(x)+\frac{\sigma^2}{2}f''(x)+\int_{(0,\infty)}[f(x-z)-f(x)+f'(x)z{\bf1}_{\{0<z\le1\}}]\,\nu(dz).$$ A function is sufficiently smooth when it is $C^1(0,\infty)$ for bounded variation $X$ and $C^2(0,\infty)$ for unbounded variation $X$. Under the main theorem's hypotheses, the candidate value function $v_{b^*}$ is sufficiently smooth: continuously differentiable on $(0,\infty)$ when $X$ has bounded variation, and twice continuously differentiable there when $X$ has unbounded variation.
--
--   **Lemma 6: equivalence between the HJB inequality and the derivative condition.**
--
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.Assume the Lévy measure has a completely monotone density on $(0,\infty)$.Let $W=W^{(q)}$ be the $q$-scale function of $X$, and let $\mathbb W^{(q)}$ be the $q$-scale function of $Y_t=X_t-\delta t$. Put $\Phi(q)=\sup\{\lambda\ge0:\psi(\lambda)=q\}$ and $\varphi(q)=\inf\{\lambda\ge0:\psi(\lambda)-\delta\lambda=q\}$.The generator is $$\Gamma f(x)=\gamma f'(x)+\frac{\sigma^2}{2}f''(x)+\int_{(0,\infty)}[f(x-z)-f(x)+f'(x)z{\bf1}_{\{0<z\le1\}}]\,\nu(dz).$$ A function is sufficiently smooth when it is $C^1(0,\infty)$ for bounded variation $X$ and $C^2(0,\infty)$ for unbounded variation $X$.Define $$h(b)=\varphi(q)e^{\varphi(q)b}\int_b^\infty e^{-\varphi(q)y}W^{(q)\prime}(y)\,dy=\varphi(q)\int_0^\infty e^{-\varphi(q)u}W^{(q)\prime}(u+b)\,du.$$ The value of refraction at level $b$ is $$v_b(x)=-\delta\int_0^{x-b}\mathbb W^{(q)}(y)\,dy+\frac{W^{(q)}(x)+\delta\int_b^x\mathbb W^{(q)}(x-y)W^{(q)\prime}(y)\,dy}{h(b)},\quad x\ge0,$$ and $v_b(x)=W^{(q)}(x)/h(b)$ for $x\le b$. The candidate satisfies $$ (\Gamma-q)v_{b^*}(x)=0,\quad 0<x\le b^*,$$ and $$ (\Gamma-q)v_{b^*}(x)-\delta v_{b^*}'(x)+\delta=0,\quad x>b^*.$$ Consequently the verification inequality is equivalent to $$v_{b^*}'(x)\ge1\ (0<x\le b^*),\qquad v_{b^*}'(x)\le1\ (x>b^*).$$
--
--   **Lemma 7: derivative inequalities for the optimal refraction value.**
--
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.Assume the Lévy measure has a completely monotone density on $(0,\infty)$.Let $W=W^{(q)}$ be the $q$-scale function of $X$, and let $\mathbb W^{(q)}$ be the $q$-scale function of $Y_t=X_t-\delta t$. Put $\Phi(q)=\sup\{\lambda\ge0:\psi(\lambda)=q\}$ and $\varphi(q)=\inf\{\lambda\ge0:\psi(\lambda)-\delta\lambda=q\}$.Define $$h(b)=\varphi(q)e^{\varphi(q)b}\int_b^\infty e^{-\varphi(q)y}W^{(q)\prime}(y)\,dy=\varphi(q)\int_0^\infty e^{-\varphi(q)u}W^{(q)\prime}(u+b)\,du.$$ The value of refraction at level $b$ is $$v_b(x)=-\delta\int_0^{x-b}\mathbb W^{(q)}(y)\,dy+\frac{W^{(q)}(x)+\delta\int_b^x\mathbb W^{(q)}(x-y)W^{(q)\prime}(y)\,dy}{h(b)},\quad x\ge0,$$ and $v_b(x)=W^{(q)}(x)/h(b)$ for $x\le b$. If the Lévy measure has a completely monotone density, then the refraction value at $b^*$ satisfies $$v_{b^*}'(x)\ge1\quad(0<x\le b^*),\qquad v_{b^*}'(x)\le1\quad(x>b^*).$$ This is the key estimate in the proof of the main theorem.
--
--   **Theorem 1: optimality of a refraction strategy.**
--
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.Assume the Lévy measure has a completely monotone density on $(0,\infty)$.A dividend strategy is an adapted, left-continuous, nonnegative, nondecreasing cumulative process $L$. In this problem it is absolutely continuous, $L_t=\int_0^t\ell_s\,ds$, with a rate satisfying $0\le\ell_s\le\delta$. The controlled reserve is $U_t=x+X_t-L_t$, and ruin is $\sigma^\pi=\inf\{t>0:U_t<0\}$. Its value is $v_\pi(x)=\mathbb E_x[\int_0^{\sigma^\pi}e^{-qt}\ell_t\,dt]$. The optimal value is the supremum over this rate-constrained class.For threshold $b\ge0$, the refraction strategy pays at rate $\delta$ when its controlled reserve is above $b$ and zero when it is at or below $b$. Its reserve solves $dU_t=dX_t-\delta{\bf1}_{\{U_t>b\}}dt$. The existence and uniqueness of this strong solution under the standing condition is established in Kyprianou and Loeffen (2010), *Refracted Lévy processes*.Define $$h(b)=\varphi(q)e^{\varphi(q)b}\int_b^\infty e^{-\varphi(q)y}W^{(q)\prime}(y)\,dy=\varphi(q)\int_0^\infty e^{-\varphi(q)u}W^{(q)\prime}(u+b)\,du.$$ The value of refraction at level $b$ is $$v_b(x)=-\delta\int_0^{x-b}\mathbb W^{(q)}(y)\,dy+\frac{W^{(q)}(x)+\delta\int_b^x\mathbb W^{(q)}(x-y)W^{(q)\prime}(y)\,dy}{h(b)},\quad x\ge0,$$ and $v_b(x)=W^{(q)}(x)/h(b)$ for $x\le b$. If the Lévy measure has a completely monotone density, the admissible dividend strategies are absolutely continuous with rates bounded between zero and $\delta$, and the standing drift condition holds, then an optimal strategy is a refraction strategy. The optimal threshold is $b^*$, the largest global minimiser of $h$. The theorem is conditional on the strong solution of the refracted SDE, whose existence and uniqueness are established in the preceding refracted-process paper.
--
--   **Example 1: a Gamma(2,1) risk process for which no refraction strategy is optimal.**
--
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$. Let the claim-size density be $z e^{-z}$ with arrival rate $10$, so the Lévy density is $10ze^{-z}$, and let the premium rate be $c=20.67$. Take $q=0.1$ and $\delta=20.59$. Then $X$ is a Cramér–Lundberg risk process with Gamma$(2,1)$ claims. Its scale function has a three-term exponential representation from the three distinct roots of $\psi(\theta)-q$. In this example $W^{(q)\prime\prime}(x)>0$ for all $x>0$, so the singular reflection problem has optimal barrier zero. For the rate-capped problem, $h$ is strictly increasing and $b^*=0$. Nevertheless $v_0'(3.15)=1.0005>1$, so the HJB condition fails and the refraction strategy at zero is not optimal. Since no positive refraction threshold maximises the candidate value at zero, no refraction strategy is optimal for this restricted problem.
--
--   **Corollary 1: complete characterisation of the optimal refraction threshold.**
--
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.Assume the Lévy measure has a completely monotone density on $(0,\infty)$.Let $W=W^{(q)}$ be the $q$-scale function of $X$, and let $\mathbb W^{(q)}$ be the $q$-scale function of $Y_t=X_t-\delta t$. Put $\Phi(q)=\sup\{\lambda\ge0:\psi(\lambda)=q\}$ and $\varphi(q)=\inf\{\lambda\ge0:\psi(\lambda)-\delta\lambda=q\}$.Set $a^*=\sup\{a\ge0:W^{(q)\prime}(a)\le W^{(q)\prime}(x)\text{ for every }x\ge0\}$, interpreting $W^{(q)\prime}(0)$ as its right derivative. Set $b^*=\sup\{b\ge0:h(b)\le h(x)\text{ for every }x\ge0\}$, the largest global minimiser of $h$. The optimal threshold is the unique point $b^*\in[0,a^*)$ minimising $h$. It is positive precisely in the three cases stated in Lemma 3: a Gaussian component with $\varphi(q)<2\delta/\sigma^2$; zero Gaussian coefficient and finite jump activity with $\varphi(q)<\delta(\nu(0,\infty)+q)/(c(c-\delta))$; or zero Gaussian coefficient and infinite jump activity. Otherwise $b^*=0$.
-- source:
--   Original cumulative conjunction of Lemmas 1–7, Theorem 1, Corollary 1, Equation (8)/(10), and Example 1. A. E. Kyprianou, R. Loeffen and J.-L. Pérez (2012), Optimal control with absolutely continuous strategies for spectrally negative Lévy processes, Journal of Applied Probability 49(1), 150–166, DOI:10.1239/jap/1331216839. Published paper: https://people.bath.ac.uk/ak257/KLP12.pdf. TeX preprint v1 (13 August 2010): https://arxiv.org/abs/1008.2363.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.main_results :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W),
      Tendsto W (𝓝[>] (0 : ℝ))
        (𝓝 (if X.BoundedVariation then X.drift⁻¹ else 0)) ∧
      ((0 < X.σ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0)
          (𝓝 (2 / X.σ ^ 2))) ∧
       (X.σ = 0 → X.ν (Iio (0 : ℝ)) < ⊤ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0)
          (𝓝 (((X.ν (Iio (0 : ℝ))).toReal + q) / (X.drift ^ 2)))) ∧
       (X.σ = 0 → X.ν (Iio (0 : ℝ)) = ⊤ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0) atTop))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hcm : CompletelyMonotoneDensity X)
    (p : ℝ) (hp : IsRoot X.ψ q p),
      (∃ f : ℝ → ℝ, CompletelyMonotone f ∧
        ∀ x > (0 : ℝ),
          W x = (deriv X.ψ p)⁻¹ * Real.exp (p*x) - f x) ∧
      (∀ x > (0 : ℝ), 0 < deriv W x) ∧
      StrictConvexOn ℝ (Ioi 0) (fun x => Real.log (deriv W x)) ∧
      IsGreatest (aMinimizers W) (aStar W) ∧
      (∀ x y : ℝ, 0 < x → x < y → y ≤ aStar W →
        deriv W y < deriv W x) ∧
      (∀ x y : ℝ, aStar W ≤ x → x < y →
        deriv W x < deriv W y)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (b : ℝ) (hb : 0 ≤ b) (hpos : 0 < hFunction Wtilde W q δ φ b)
    (U : ℝ → ℝ≥0 → Ω → ℝ) (hU : RefractionFamily X δ b U),
      (∀ x ≥ (0 : ℝ),
        strategyValue X q x δ (refractionRate b δ (U x)) =
          refractionValue Wtilde W q δ φ b x) ∧
      (∀ x ≥ (0 : ℝ), x ≤ b →
        refractionValue Wtilde W q δ φ b x =
          W x / hFunction Wtilde W q δ φ b)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a),
      IsGreatest (bMinimizers Wtilde W q δ φ) (bStar Wtilde W q δ φ) ∧
      0 ≤ bStar Wtilde W q δ φ ∧
      bStar Wtilde W q δ φ < a ∧
      (∀ b : ℝ, 0 ≤ b → b < bStar Wtilde W q δ φ →
        hFunction Wtilde W q δ φ (bStar Wtilde W q δ φ) <
          hFunction Wtilde W q δ φ b) ∧
      (∀ b : ℝ, bStar Wtilde W q δ φ < b →
        hFunction Wtilde W q δ φ (bStar Wtilde W q δ φ) <
          hFunction Wtilde W q δ φ b) ∧
      (∀ b > (0 : ℝ),
        deriv (fun y => hFunction Wtilde W q δ φ y) b =
          φ * (hFunction Wtilde W q δ φ b - deriv W b)) ∧
      (bStar Wtilde W q δ φ > 0 ↔
        ((0 < X.σ ∧ φ < 2*δ/X.σ ^ 2) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) < ⊤ ∧
           φ < δ*((X.ν (Iio (0 : ℝ))).toReal+q) /
             (X.drift*(X.drift-δ))) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) = ⊤)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (ell : ℝ → ℝ≥0 → Ω → ℝ) (hEll : AdmissibleRateFamily X δ ell)
    (v : ℝ → ℝ) (hvalue : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (ell x) = v x)
    (hsmooth : SufficientlySmooth X v)
    (hzero : ContinuousWithinAt v (Ici 0) 0)
    (hHJB : generatorHJB X q δ v),
      ∀ x ≥ (0 : ℝ), v x = optimalValue X q δ x) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (hb : IsGreatest (bMinimizers Wtilde W q δ φ) (bStar Wtilde W q δ φ)),
      SufficientlySmooth X (refractionValue Wtilde W q δ φ
      (bStar Wtilde W q δ φ))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b),
      generatorIdentities X q δ b (refractionValue Wtilde W q δ φ b) ∧
      (generatorHJB X q δ (refractionValue Wtilde W q δ φ b) ↔
        derivativeCondition b (refractionValue Wtilde W q δ φ b))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b),
      derivativeCondition b (refractionValue Wtilde W q δ φ b)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b)
    (U : ℝ → ℝ≥0 → Ω → ℝ) (hU : RefractionFamily X δ b U)
    (hvalue : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (refractionRate b δ (U x)) = refractionValue Wtilde W q δ φ b x),
      RefractionOptimal X q δ b U) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (W Wtilde : ℝ → ℝ)
    (hW : IsScaleFunction X (1/10) W)
    (hWt : IsScale (fun θ => X.ψ θ - (2059/100)*θ) (1/10) Wtilde)
    (hBV : X.BoundedVariation) (hc : X.drift = 2067/100)
    (hdensity : LevyDensity X (fun z => 10*z*Real.exp (-z)))
    (hψ : ∀ θ ≥ (0 : ℝ),
      X.ψ θ = (2067/100)*θ - 10*(1-((1+θ)⁻¹)^2))
    (p φ : ℝ)
    (hp : IsRoot X.ψ (1/10) p)
    (hφ : IsRoot (fun θ => X.ψ θ - (2059/100)*θ) (1/10) φ),
      (∀ x > (0 : ℝ), 0 < iteratedDeriv 2 W x) ∧
      (∀ b ≥ (0 : ℝ), ∀ y > b,
        hFunction Wtilde W (1/10) (2059/100) φ b <
          hFunction Wtilde W (1/10) (2059/100) φ y) ∧
      bStar Wtilde W (1/10) (2059/100) φ = 0 ∧
      1 < deriv (refractionValue Wtilde W (1/10) (2059/100) φ 0) (315/100) ∧
      (∀ b ≥ (0 : ℝ), ∀ U : ℝ → ℝ≥0 → Ω → ℝ,
        RefractionFamily X (2059/100) b U →
          ¬ (∀ x ≥ (0 : ℝ),
            strategyValue X (1/10) x (2059/100)
              (refractionRate b (2059/100) (U x)) =
              optimalValue X (1/10) (2059/100) x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a),
      IsGreatest (bMinimizers Wtilde W q δ φ) (bStar Wtilde W q δ φ) ∧
      bStar Wtilde W q δ φ < a ∧
      (bStar Wtilde W q δ φ > 0 ↔
        ((0 < X.σ ∧ φ < 2*δ/X.σ ^ 2) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) < ⊤ ∧
           φ < δ*((X.ν (Iio (0 : ℝ))).toReal+q) /
             (X.drift*(X.drift-δ))) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) = ⊤)))) := by sorry
