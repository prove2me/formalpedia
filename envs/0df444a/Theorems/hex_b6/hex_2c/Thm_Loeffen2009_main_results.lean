-- Prove2me | Theorems.hex_b6.hex_2c.Thm_Loeffen2009_main_results
-- name    : Loeffen2009.main_results
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T23:11:26.337487+00:00
-- url     : https://prove2.me/theorems/b62c52a0-0798-4f9d-a33e-ad4046f06170
-- title:
--   Complete mathematical results of Loeffen (2009) on dividend transaction costs
-- statement:
--   The following independently quantified propositions hold.
--
--   **Proposition 1: shape of the scale derivative.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Suppose the Lévy measure has a nonnegative log-convex density $\pi$ of the negative jump magnitudes, allowing the identically zero density. Write $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Let $a^*$ denote the real supremum of the global minimisers of $d$ on $[0,\infty)$. Then $a^*$ is the greatest minimiser. The scale function is continuously differentiable on $(0,\infty)$ and, if $X$ has unbounded variation, $W'$ is Lipschitz on every positive compact interval. There exists $a'\in[0,a^*]$ such that $W'$ is strictly decreasing on $(0,a')$, equals the minimum on positive points of $[a',a^*)$, and is strictly increasing and strictly convex on $(a^*,\infty)$.
--
--   **Proposition 2: value of the two-threshold strategy.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Assume the filtration is right-continuous and complete at time zero. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. For any $0\le a<b$ and $x\ge0$, the strategy which pays a lump sum reducing the reserve to $a$ on reaching $b$ (or immediately if the initial reserve is at least $b$) is admissible. Its expected discounted net dividends, counted at or before ruin, equal $$v_{a,b}(x)=\begin{cases}\dfrac{b-a-\beta}{W(b)-W(a)}W(x),&0\le x\le b,\\ x-a-\beta+\dfrac{b-a-\beta}{W(b)-W(a)}W(a),&x>b.\end{cases}$$ The value is signed, including when a dividend is smaller than its transaction cost.
--
--   **Proposition 3: minimising threshold pairs and first-order equations.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Assume $W\in C^1(0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. Then $C^*$ is nonempty. For every $(a,b)\in C^*$, $$W'(b)=g(a,b),\qquad a=0\ \text{or}\ W'(a)=W'(b).$$
--
--   **Corollary 4: equivalence with the classical barrier value.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Assume $W\in C^1(0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. Write $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Let $a^*$ denote the real supremum of the global minimisers of $d$ on $[0,\infty)$. Let $(a,b)\in C^*$. Then $a^*$ is the greatest minimiser of the scale derivative, and for every real $x$ the analytic value of the two-threshold policy equals the classical barrier-value function at level $b$: both are zero for $x<0$, equal to $W(x)/W'(b)$ for $0\le x\le b$, and equal to $x-b+W(b)/W'(b)$ for $x>b$. Moreover $d(a^*)<d(b)$.
--
--   **Lemma 5: impulse intervention inequality.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Assume $W\in C^1(0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. For $(a,b)\in C^*$ write $v_{a,b}$ for the analytic two-threshold value, equal to $W(x)/g(a,b)$ on $0\le x\le b$, to $x-a-\beta+W(a)/g(a,b)$ above $b$, and to zero on negative reserves. If $(a,b)\in C^*$, then $$v_{a,b}(x)-v_{a,b}(y)\ge x-y-\beta,\qquad x\ge y\ge0.$$
--
--   **Lemma 6: impulse-control verification theorem.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Assume the filtration is right-continuous and complete at time zero. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Assume $W\in C^1(0,\infty)$. If $X$ has unbounded variation, assume in addition that $W'$ is Lipschitz on every compact interval contained in $(0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. For $(a,b)\in C^*$ write $v_{a,b}$ for the analytic two-threshold value, equal to $W(x)/g(a,b)$ on $0\le x\le b$, to $x-a-\beta+W(a)/g(a,b)$ above $b$, and to zero on negative reserves. A pair is optimal if its two-threshold strategy is admissible for each $x\ge0$ and its expected discounted net dividends equal the supremum over admissible pure-jump strategies. Dividends are counted at or before ruin, and a positive lump sum incurs the cost $\beta$. Suppose $(a,b)\in C^*$, the compensated jump integral of $v_{a,b}$ is integrable for Lebesgue-almost every $x>0$, and $(\Gamma-q)v_{a,b}(x)\le0$ for Lebesgue-almost every $x>0$. Then $(a,b)$ is optimal.
--
--   **Theorem 7: optimality from eventual monotonicity.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Assume the filtration is right-continuous and complete at time zero. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Assume $W\in C^1(0,\infty)$. If $X$ has unbounded variation, assume in addition that $W'$ is Lipschitz on every compact interval contained in $(0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. A pair is optimal if its two-threshold strategy is admissible for each $x\ge0$ and its expected discounted net dividends equal the supremum over admissible pure-jump strategies. Dividends are counted at or before ruin, and a positive lump sum incurs the cost $\beta$. If $(a,b)\in C^*$ and $W'$ is nondecreasing on $[b,\infty)$, then $(a,b)$ is optimal.
--
--   **Theorem 8: unique optimal threshold pair and critical cost.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Assume the filtration is right-continuous and complete at time zero. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Suppose the Lévy measure has a nonnegative log-convex density $\pi$ of the negative jump magnitudes, allowing the identically zero density. Write $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Let $a^*$ denote the real supremum of the global minimisers of $d$ on $[0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. A pair is optimal if its two-threshold strategy is admissible for each $x\ge0$ and its expected discounted net dividends equal the supremum over admissible pure-jump strategies. Dividends are counted at or before ruin, and a positive lump sum incurs the cost $\beta$. There exist a shape threshold $a'\in[0,a^*]$ as in Proposition 1, a critical cost $B\in[-\infty,\infty]$, and a unique minimising pair $(c_1^*,c_2^*)\in\mathcal D_\beta$. The pair is optimal, and every optimal two-threshold pair $0\le c_1<c_2$ equals it. Define $B=0$ if $a'=0$; if $a'>0$ and $d(0)=+\infty$, set $B=+\infty$; otherwise there is $z>a^*$ with $d(z)=d(0)$ and $B=z-(W(z)-W(0))/d(0)$. Then $$c_1^*=0\quad\Longleftrightarrow\quad \beta\ge B\ \text{or}\ a'=0.$$
--
--   **Section 4: one-dimensional threshold optimisation.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Suppose the Lévy measure has a nonnegative log-convex density $\pi$ of the negative jump magnitudes, allowing the identically zero density. Write $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Let $a^*$ denote the real supremum of the global minimisers of $d$ on $[0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. There exist $a'$, $B$ as in Theorem 8, a strictly decreasing matching function $s:(0,a')\to(a^*,\infty)$ with $W'(s(x))=W'(x)$, and $b_0>\max(\beta,a^*)$. The function $g_0(b)=g(0,b)$ is strictly decreasing on $(\beta,b_0)$ and strictly increasing on $(b_0,\infty)$, with $g_0(b_0)=W'(b_0)$. If $a'=0$ or $\beta\ge B$, then $C^*=\{(0,b_0)\}$. Otherwise $C^*=\{(c,s(c))\}$ for some $0<c<a'$ with $s(c)-c>\beta$, and $c$ is the unique solution of $g(x,s(x))=W'(x)$ among $0<x<a'$ with $s(x)-x>\beta$.
--
--   **Example 1: stable scale function and optimal thresholds.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Assume the filtration is right-continuous and complete at time zero. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Let $1<\alpha<2$ and $\psi(\theta)=\theta^\alpha$ for $\theta\ge0$. The density of negative jump magnitudes is $\alpha(\alpha-1)z^{-1-\alpha}/\Gamma(2-\alpha)$ for $z>0$. For $x\ge0$, $$W(x)=\sum_{n=0}^\infty\frac{q^n x^{\alpha(n+1)-1}}{\Gamma(\alpha(n+1))}.$$ The right-hand scale derivative at zero is infinite. There exists a unique minimising pair $(a,b)$ with $a>0$ and $b>a+\beta$, and it is optimal. For $\alpha=3/2$, $q=1/10$, $\beta=1$, the pair satisfies $2/5<a<1/2$ and $24/5<b<5$.
--
--   **Example 2: Erlang-two claims, nonoptimality and optimality.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Assume the filtration is right-continuous and complete at time zero. Let $q=1/10$, $\sigma=0$ and $\psi(\theta)=(107/5)\theta-10+10/(1+\theta)^2$ for $\theta\ge0$. Let $W$ be its $q$-scale function. Suppose the cubic $P(\theta)=((107/5)\theta-10-q)(1+\theta)^2+10$ factors as $(107/5)\prod_{i=1}^3(\theta-r_i)$ with distinct real roots. Then for $x\ge0$, $$W(x)=\sum_{i=1}^3\frac{(1+r_i)^2e^{r_i x}}{(107/5)\prod_{j\ne i}(r_i-r_j)}.$$ For $\beta=3/200$, the unique minimiser $(a,b)$ satisfies $a=0$, $3/10<b<1/3$, and $v_{a,b}(6)<v_{8,12}(6)$. No two-threshold pair is optimal for this cost. For $\beta=1/5$, there is a unique minimiser $(a,b)$ with $5<a<7$, $14<b<16$ and $W'$ nondecreasing on $[b,\infty)$; this pair is optimal.
-- source:
--   Derived conjunction of all eight numbered results, the scalar search procedure and the two examples. R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2009.main_results :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hlc : Loeffen2009.logConvexDensity X π),
      IsGreatest (Loeffen2009.scaleMinimisers W) (Loeffen2009.aStar W) ∧
      Loeffen2009.sufficientlySmooth X W ∧
      ∃ a : ℝ, Loeffen2009.derivativeShape W a) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β),
      ∀ a b x : ℝ, 0 ≤ a → a < b → 0 ≤ x →
      Loeffen2009.admissible X x (Loeffen2009.strategy X x a b) ∧
      Loeffen2009.dividendValue X q x β (Loeffen2009.strategy X x a b) =
        (Loeffen2009.analyticValue W β a b x : EReal)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)),
      (Loeffen2009.minimisers W β).Nonempty ∧
      ∀ p ∈ Loeffen2009.minimisers W β,
        deriv W p.2 = Loeffen2009.ratio W β p ∧
        (p.1 = 0 ∨ deriv W p.1 = deriv W p.2)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (p : ℝ × ℝ) (hp : p ∈ Loeffen2009.minimisers W β),
      IsGreatest (Loeffen2009.scaleMinimisers W) (Loeffen2009.aStar W) ∧
      (∀ x : ℝ, Loeffen2009.analyticValue W β p.1 p.2 x = barrierValue W p.2 x) ∧
      scaleDeriv W (Loeffen2009.aStar W) < scaleDeriv W p.2) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (p : ℝ × ℝ) (hp : p ∈ Loeffen2009.minimisers W β),
      ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      x-y-β ≤ Loeffen2009.analyticValue W β p.1 p.2 x -
        Loeffen2009.analyticValue W β p.1 p.2 y) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (hsmooth : Loeffen2009.sufficientlySmooth X W)
    (p : ℝ × ℝ) (hp : p ∈ Loeffen2009.minimisers W β)
    (hgen : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      X.GeneratorIntegrable (Loeffen2009.analyticValue W β p.1 p.2) x ∧
      X.generator (Loeffen2009.analyticValue W β p.1 p.2) x -
        q * Loeffen2009.analyticValue W β p.1 p.2 x ≤ 0),
      Loeffen2009.optimal X q β p) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (hsmooth : Loeffen2009.sufficientlySmooth X W)
    (p : ℝ × ℝ) (hp : p ∈ Loeffen2009.minimisers W β)
    (hmono : MonotoneOn (deriv W) (Ici p.2)),
      Loeffen2009.optimal X q β p) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (π : ℝ → ℝ) (hlc : Loeffen2009.logConvexDensity X π),
      ∃ a : ℝ, ∃ B : EReal, ∃ p : ℝ × ℝ,
      Loeffen2009.derivativeShape W a ∧ Loeffen2009.criticalCost W a B ∧
      Loeffen2009.minimisers W β = {p} ∧
      p ∈ Loeffen2009.domain β ∧ Loeffen2009.optimal X q β p ∧
      (∀ r : ℝ × ℝ, 0 ≤ r.1 → r.1 < r.2 →
        Loeffen2009.optimal X q β r → r = p) ∧
      (p.1 = 0 ↔ B ≤ (β : EReal) ∨ a = 0)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (π : ℝ → ℝ) (hlc : Loeffen2009.logConvexDensity X π),
      ∃ a : ℝ, ∃ B : EReal, ∃ s : ℝ → ℝ, ∃ b₀ : ℝ,
      Loeffen2009.derivativeShape W a ∧ Loeffen2009.criticalCost W a B ∧
      (∀ x ∈ Ioo 0 a, Loeffen2009.aStar W < s x ∧ deriv W (s x) = deriv W x) ∧
      StrictAntiOn s (Ioo 0 a) ∧
      max β (Loeffen2009.aStar W) < b₀ ∧
      StrictAntiOn (fun b => Loeffen2009.ratio W β (0,b)) (Ioo β b₀) ∧
      StrictMonoOn (fun b => Loeffen2009.ratio W β (0,b)) (Ioi b₀) ∧
      Loeffen2009.ratio W β (0,b₀) = deriv W b₀ ∧
      ((a = 0 ∨ B ≤ (β : EReal)) →
        Loeffen2009.minimisers W β = {(0,b₀)}) ∧
      ((0 < a ∧ (β : EReal) < B) →
        ∃ c : ℝ, c ∈ Ioo 0 a ∧ c+β < s c ∧
          Loeffen2009.minimisers W β = {(c,s c)} ∧
          Loeffen2009.ratio W β (c,s c) = deriv W c ∧
          (∀ x ∈ Ioo 0 a, x+β < s x →
            (Loeffen2009.ratio W β (x,s x) = deriv W x ↔ x = c)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (α : ℝ) (hα : 1 < α ∧ α < 2)
    (hψ : ∀ θ : ℝ, 0 ≤ θ → X.ψ θ = Real.rpow θ α),
      X.ν = volume.withDensity (fun z : ℝ => if z < 0 then
        ENNReal.ofReal (α*(α-1)/Real.Gamma (2-α)*Real.rpow (-z) (-1-α)) else 0) ∧
      (∀ x : ℝ, 0 ≤ x → W x = ∑' n : ℕ,
        q^n * Real.rpow x (α*((n : ℝ)+1)-1) /
          Real.Gamma (α*((n : ℝ)+1))) ∧
      scaleDeriv W 0 = ⊤ ∧
      ∃ p : ℝ × ℝ, Loeffen2009.minimisers W β = {p} ∧
        0 < p.1 ∧ p.1+β < p.2 ∧ Loeffen2009.optimal X q β p ∧
        ((α = 3/2 ∧ q = 1/10 ∧ β = 1) →
          p.1 ∈ Ioo (2/5 : ℝ) (1/2) ∧ p.2 ∈ Ioo (24/5 : ℝ) 5)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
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
        (107/5)*∏ i, (θ-r i)),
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
        MonotoneOn (deriv W) (Ici p.2) ∧ Loeffen2009.optimal X q (1/5) p)) := by sorry
