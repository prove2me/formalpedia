-- Prove2me | Theorems.hex_50.hex_bf.Thm_IdentityTesting39_ExactRadius_head_margin_light
-- name    : IdentityTesting39.ExactRadius.head_margin_light
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:52:22.914954+00:00
-- url     : https://prove2.me/theorems/50bff758-824d-444d-9c3d-39682ade272e
-- title:
--   §6.2: strict excess margin by proportional augmentation when every tail atom is light
-- statement:
--   There are absolute constants $K,j_1>0$ with the following property. Let $q$ be a probability vector on a finite label set, $i_0$ a largest label with $h=q_{i_0}\in[1/8,1)$, $\alpha=1-h$, $n>0$ with $n\alpha\ge1$, and $\varepsilon>0$. Suppose every tail atom is light, $q_i<\alpha/40000$ for $i\ne i_0$, and the prepared tail laws $\mathrm{TP}(\ell_i,u_i,p_i)$ satisfy
--
--   $$\sum_{i\ne i_0}\mathbb E(U_i-q_i)_+\ge\varepsilon,\qquad n\sum_{i\ne i_0}T_{q_i}(m_i)\le j,\qquad n^2\sum_{i\ne i_0}\Phi_{q_i}\bigl(\mathbb E(U_i-q_i)^2\bigr)\le j,$$
--
--   with $0<j\le j_1$. Then there are augmented two-point tail laws and a set $A$ of local coordinates forming an augmented family with constant $K$: the expected tail excess exceeds $\varepsilon$ by a margin whose square is at least $100$ times the total excess variance, the tail means total at most $15/16$, the summed variance satisfies $nV\le K\sqrt j$, the χ² and total-variation budgets of §6.3 are $O(j)$ and $O(\sqrt j)$, and $n\sum_i(\sqrt{r_i}-\sqrt{q_i})^2\le K\sqrt j$ with head mean $r_{i_0}=1-\sum_{\text{tail}}m_i$.
--
--   This is the second case of §6.2 with $L=20$ and $\eta=1/(100L^2)$: the total excess is raised by $\delta=L\sqrt V$ (plus a vanishing amount), distributed proportionally to the reference masses through the upper support points, which increases each mean and excess by the same amount.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §6.1 (Δ± bounds, variance bound (12), printed pp.7–8), §6.2 second case 'Now suppose every tail atom satisfies q_i < ηα' (printed p.8) with L = 20, η = 1/(100L²), §6.3 (printed p.9), Appendix C.3, C.5

import Definitions.hex_fc.hex_0f.Def_IdentityTesting39_ExactRadius_HeadLaws

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §6.2 (all tail atoms light) and §6.3, printed pp.8–9: proportional augmentation. -/
theorem head_margin_light :
    ∃ K j₁ : ℝ, 0 < K ∧ 0 < j₁ ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n j : ℝ) (i₀ : ι) (lo hi p : ι → ℝ),
      ProbabilityVector q → Largest q i₀ → 1/8 ≤ q i₀ → q i₀ < 1 → 0 < n → 1 ≤ n*(1-q i₀) →
      0 < ε → HeadPreparedFamily q ε n j i₀ lo hi p → 0 < j → j ≤ j₁ →
      (∀ i, i ≠ i₀ → q i < (1 - q i₀)/40000) →
      ∃ (lo' hi' p' : ι → ℝ) (A : Finset ι), HeadAugmentedFamily q ε n K j i₀ lo' hi' p' A := by sorry

end IdentityTesting39.ExactRadius
