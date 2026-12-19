-- Prove2me | Theorems.hex_5f.hex_c4.Thm_ProperEqExtensive_Sec5_planMixture_improve
-- name    : ProperEqExtensive.Sec5.planMixture_improve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:56:24.025474+00:00
-- url     : https://prove2.me/theorems/5fc4c7a0-4ceb-5bc1-8c25-5ea314a0d557
-- title:
--   Improving non-proper plan-mixture vertices
-- statement:
--   Improvement step for **plan-mixture** strategies: a plan-mixture vertex that is not of the proper form can be strictly improved for every geometric parameter $\eta\in(0,1)$.
--
--   Let $T$ be a tree-form decision problem with sequence set $\Sigma$, $|\Sigma|=d$, and utility vector $u$. Let $u^*(\sigma)$ be the value of LP (3). A plan-mixture vertex consists of
--
--   - a pure plan $b_\sigma$ playing to $\sigma$, for each $\sigma\in\Sigma$, and
--   - a ranking $\pi:\Sigma\to\{0,\dots,d-1\}$ (a bijection).
--
--   Its unnormalized symbolic utility is
--
--   $$
--   V_{\pi,b}(\eta)=\sum_{\sigma\in\Sigma}\eta^{\pi(\sigma)}\,\langle b_\sigma,u\rangle .
--   $$
--
--   **Claim.** Suppose it is *not* the case that every $b_\sigma$ is optimal ($\langle b_\sigma,u\rangle=u^*(\sigma)$) and $\pi$ is $u^*$-consistent ($u^*(\sigma)<u^*(\sigma')\Rightarrow\pi(\sigma')<\pi(\sigma)$). Then there is another plan-mixture vertex $(\pi',b')$ with
--
--   $$
--   V_{\pi,b}(\eta)<V_{\pi',b'}(\eta)\qquad\text{for every }0<\eta<1 .
--   $$
--
--   The normalizer $\sum_\sigma\eta^{\pi(\sigma)}=\sum_{k<d}\eta^k$ does not depend on $\pi$. So the claim says that in the symbolic order $\eta\to0^+$, every best plan-mixture vertex has optimal plans and a $u^*$-consistent ranking. Together with the plan-mixture best-response lemma (`Sec5.planMixture_seqProperBR`), any symbolic best response over plan-mixture vertices is an $\epsilon$-sequentially proper best response. This is the step needed to run the symbolic local-search framework of Anagnostides et al., invoked for Theorem 5.7(3), on the sequence form.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4 (LP (3), p. 9) and proof of Theorem 5.7(3) (PDF p. 18); companion of Sec5.planMixture_seqProperBR for the Anagnostides et al. (arXiv:2511.03968) local-search framework.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem planMixture_improve (T : TFDP) (u : Fin T.m → ℝ) (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ)
    (hb : ∀ σ, b σ ∈ T.pureThrough σ)
    (hnot : ¬ ((∀ σ, ip u (b σ) = T.ustar u σ) ∧
      ∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ)) :
    ∃ (π' : Fin T.m ≃ Fin T.m) (b' : Fin T.m → Fin T.m → ℝ), (∀ σ, b' σ ∈ T.pureThrough σ) ∧
      ∀ η : ℝ, 0 < η → η < 1 →
        ∑ σ, η ^ (π σ : ℕ) * ip u (b σ) < ∑ σ, η ^ (π' σ : ℕ) * ip u (b' σ) := by sorry

end ProperEqExtensive.Sec5
