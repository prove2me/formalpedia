-- Prove2me | Theorems.hex_4d.hex_b1.Thm_LoeffenRenaud2010_lemma51
-- name    : LoeffenRenaud2010.lemma51
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:10:06.873481+00:00
-- url     : https://prove2.me/theorems/4db1b4e7-0670-5489-8133-122fc454302a
-- title:
--   Lemma 5.1: affine-penalty verification with locally Lipschitz derivative
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume its filtration is right-continuous and complete at time zero. Fix $q>0$. Let $S\in\mathbb R$ and $0<K\le1$. For ordinary admissible strategies, the dividend process is adapted, nondecreasing, left-continuous and initially zero. Right-jump payments cannot exceed reserves before ruin or at time zero; no dividend is paid at a strictly positive ruin time. Ruin is the first time the controlled surplus is strictly negative, interpreted as an infimum. The terminal reserve is the post-payment reserve at finite ruin. The value is expected discounted dividends on $[0,\tau)\cup\{0\}$ plus the discounted terminal payoff $S+KU_\tau$, zero terminal payoff at infinite ruin, in the extended reals. A separate immediate liquidation action pays $x+S$ at initial reserve $x\ge0$. The optimal value is the supremum over ordinary admissible strategies and this action. Let $(D_x)_{x\ge0}$ be a family of ordinary admissible strategies whose finite values are $v(x)$. Extend $v(x)=S+Kx$ below zero. Assume $v$ is continuous on $[0,\infty)$, continuously differentiable on $(0,\infty)$, with locally Lipschitz derivative there (equivalently, locally absolutely continuous derivative with essentially bounded density on compact positive intervals). Suppose $v(0)\ge S$ and, for every $x>0$, $v'(x)\ge1$, the positive part of the compensated jump integral is finite and $\Gamma v(x)\le qv(x)$, where $\Gamma$ uses the signed extended-real jump integral and the ordinary second derivative wherever it exists. Then for every $x\ge0$, the optimal value equals $v(x)$.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 18. Explicit right continuity of the value at zero is included for a family of separately chosen policies. The extended generator is used for potentially infinite negative ruin penalties.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.lemma51
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (D : ℝ → ℝ≥0 → Ω → ℝ) (v : ℝ → ℝ)
    (hadm : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.admissible X x (D x))
    (hv : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.strategyValue X q x S K (D x) = (v x : EReal))
    (hneg : ∀ x < (0 : ℝ), v x = S+K*x)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0))
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative v)
    (hzero : S ≤ v 0)
    (hHJB : ∀ x > (0 : ℝ), 1 ≤ deriv v x ∧
      LoeffenRenaud2010.generatorPositiveFinite X v x ∧
      LoeffenRenaud2010.generator X v x ≤ (q*v x : ℝ)) :
    ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.valueFunction X q x S K = (v x : EReal) := by sorry
