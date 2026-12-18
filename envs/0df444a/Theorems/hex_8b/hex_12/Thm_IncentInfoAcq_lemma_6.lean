-- Prove2me | Theorems.hex_8b.hex_12.Thm_IncentInfoAcq_lemma_6
-- name    : IncentInfoAcq.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:44.554222+00:00
-- url     : https://prove2.me/theorems/8b127c95-c795-5c73-b9b9-fa0ca77f6e47
-- title:
--   Lemma 6 — filling $\{\lambda^*|x|<\eta^{-1}(1)\}$ with full payment weakly raises $\hat\lambda$
-- statement:
--   Suppose $\varphi$ satisfies increasing elasticity above 1 and the agent has to report truthfully. Given a symmetric admissible transfer $\bar t$ with induced precision $\lambda^* = \hat\lambda(\bar t)$, the transfer
--   $$\bar t'(x) = \begin{cases}1 & \text{if } \lambda^*|x| < \eta^{-1}(1),\\ \bar t(x) & \text{otherwise}\end{cases}$$
--   induces a weakly higher precision, $\hat\lambda(\bar t') \ge \hat\lambda(\bar t)$.
--
--   Differences from the source:
--   - reading: λ̂(t) = max[argmax Ê(·; t) − c(·)] used as defined → WellPosedHat ϕ c: for every admissible t the argmax of Ê(·; t) − c has a largest element; reason: the presupposition of λ̂ (p. 43), as for λ(t) (footnote 18)
--   - encoding: a symmetric transfer rule t̄ → an admissible t̄ with t̄(−x) = t̄(x); reason: transfers are admissible throughout (p. 9)
--   - encoding: lower semicontinuous cost c(λ) of the precision λ ∈ [0, ∞) (p. 8) → c : ℝ → ℝ with LowerSemicontinuousOn c [0, ∞); reason: precisions are nonnegative; the values of c at negative arguments are never used
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Lemma 6, Appendix C, p. 43

import Mathlib
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Lemma 6** (arXiv:2410.13978v5, Appendix C, p. 43). Suppose `ϕ` satisfies
increasing elasticity above 1 and the agent has to report truthfully. Given a symmetric admissible
transfer `t̄` with induced precision `λ* = λ̂(t̄)`, the transfer `t̄′(x) = 1` if
`λ*|x| < η⁻¹(1)` and `t̄′(x) = t̄(x)` otherwise induces a weakly higher precision,
`λ̂(t̄′) ≥ λ̂(t̄)`.

**Formalization Note** At `λ* = 0`, `t̄′ ≡ 1` is not an admissible transfer, but the conclusion
`0 ≤ λ̂(t̄′)` holds there because `λ̂` is nonnegative; the agent's truthful-report problem is assumed
well posed for every admissible transfer (`WellPosedHat`). -/
theorem lemma_6 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (hIEA : IncreasingElasticityAbove ϕ 1)
    (c : ℝ → ℝ) (hc : LowerSemicontinuousOn c (Set.Ici 0)) (hwp : WellPosedHat ϕ c)
    (tb : ℝ → ℝ) (htb : IsAdmissible tb) (hsym : ∀ x, tb (-x) = tb x) :
    inducedPrecisionHat ϕ c tb ≤
      inducedPrecisionHat ϕ c
        (fun x => if inducedPrecisionHat ϕ c tb * |x| < etaInv ϕ 1 then 1 else tb x) := by sorry

end IncentInfoAcq
