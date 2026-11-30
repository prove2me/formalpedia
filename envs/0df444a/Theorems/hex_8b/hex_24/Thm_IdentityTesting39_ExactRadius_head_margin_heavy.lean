-- Prove2me | Theorems.hex_8b.hex_24.Thm_IdentityTesting39_ExactRadius_head_margin_heavy
-- name    : IdentityTesting39.ExactRadius.head_margin_heavy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:51:46.406597+00:00
-- url     : https://prove2.me/theorems/8b2441b8-593c-559f-92ec-04062c3f3e25
-- title:
--   §6.2: strict excess margin through one heavy tail atom
-- statement:
--   There are absolute constants $K,j_1>0$ with the following property. Let $q$ be a probability vector on a finite label set, $i_0$ a largest label with $h=q_{i_0}\in[1/8,1)$, $\alpha=1-h$, $n>0$ with $n\alpha\ge1$, and $\varepsilon>0$. Suppose some tail atom is heavy, $q_{j^*}\ge\alpha/40000$ for a label $j^*\ne i_0$, and the prepared tail laws $\mathrm{TP}(\ell_i,u_i,p_i)$ satisfy
--
--   $$\sum_{i\ne i_0}\mathbb E(U_i-q_i)_+\ge\varepsilon,\qquad n\sum_{i\ne i_0}T_{q_i}(m_i)\le j,\qquad n^2\sum_{i\ne i_0}\Phi_{q_i}\bigl(\mathbb E(U_i-q_i)^2\bigr)\le j,$$
--
--   with $0<j\le j_1$. Then there are augmented two-point tail laws and a set $A$ of local coordinates forming an augmented family with constant $K$ (strict excess margin with squared margin at least $100$ times the excess variance, tail means at most $15/16$, $nV\le K\sqrt j$, χ² budget $O(j)$, total-variation budget $O(\sqrt j)$, and $n\sum_i(\sqrt{r_i}-\sqrt{q_i})^2\le K\sqrt j$).
--
--   This is the first case of §6.2 with $L=20$ and $\eta=1/(100L^2)$: the heavy coordinate is replaced by its deterministic value $q_{j^*}+e_{j^*}$, preserving its excess, and then raised deterministically by $\delta=L\sqrt{V_{\mathrm{rest}}}$ (plus a vanishing amount), where $V_{\mathrm{rest}}$ is the variance of the remaining coordinates.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §6.1 (variance bound (12), printed p.8), §6.2 first case 'Suppose first that some tail coordinate has q_j ≥ ηα' (printed p.8) with L = 20, η = 1/(100L²), §6.3 (printed p.9), Appendix C.3, C.5

import Definitions.hex_fc.hex_0f.Def_IdentityTesting39_ExactRadius_HeadLaws

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §6.2 (a heavy tail atom) and §6.3, printed pp.8–9: deterministic augmentation of one atom. -/
theorem head_margin_heavy :
    ∃ K j₁ : ℝ, 0 < K ∧ 0 < j₁ ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n j : ℝ) (i₀ : ι) (lo hi p : ι → ℝ),
      ProbabilityVector q → Largest q i₀ → 1/8 ≤ q i₀ → q i₀ < 1 → 0 < n → 1 ≤ n*(1-q i₀) →
      0 < ε → HeadPreparedFamily q ε n j i₀ lo hi p → 0 < j → j ≤ j₁ →
      (∃ i, i ≠ i₀ ∧ (1 - q i₀)/40000 ≤ q i) →
      ∃ (lo' hi' p' : ι → ℝ) (A : Finset ι), HeadAugmentedFamily q ε n K j i₀ lo' hi' p' A := by sorry

end IdentityTesting39.ExactRadius
