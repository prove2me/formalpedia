-- Prove2me | Theorems.hex_9f.hex_91.Thm_ReputationExit_proposition_3_ic_from_gap
-- name    : ReputationExit.proposition_3_ic_from_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:04:26.414479+00:00
-- url     : https://prove2.me/theorems/9f912e03-0976-52b8-bb71-0121f443b5b7
-- title:
--   Proposition 3 proof: a large commitment gap $V_*-\bar V_0>D$ gives $c^*$-incentive compatibility
-- statement:
--   This is the incentive-compatibility step of the **proof of Proposition 3** (Anti-Commitment) in Luo, *Reputation in the Shadow of Exit* (Appendix, pp. 28–29). The source says: "we have first by construction and then by the definition of $D$ that $V_*-\bar V_0>D\ge v(\alpha,0)-v(\alpha,c^*)$, which implies $c^*$-incentive compatibility since $f$ is independent of $c$."
--
--   Work in the reduced environment, where a short-run response $r$ to the long-run action $c$ has survival probability $f(r,c)$ and expected flow payoff $\mathrm{pay}(r,c)=\mathbb E[f\,v]$. Fix a commitment action $c^*$ and a constant $D$. Suppose that for every $\beta\in[0,1]$ and every response $r\in N(\beta c^*)$:
--
--   1. survival does not depend on the long-run action, $f(r,c^*)=f(r,0)$, and $f(r,0)>0$;
--   2. the stage gain from deviating to $0$ is at most $D$ per unit of survival:
--   $$\mathrm{pay}(r,0)-\mathrm{pay}(r,c^*)\le f(r,0)\,D;$$
--   when $f$ does not depend on $c$ this says $v(r,0)-v(r,c^*)\le D$.
--
--   If
--   $$V_*-\bar V_0>D,$$
--   then strict $c^*$ incentive compatibility (Definition 2, Assumption 2) holds without discounting: for all $\beta\in[0,1]$ and $r\in N(\beta c^*)$,
--   $$f(r,0)\big[v(r,0)+\bar V_0\big]<f(r,c^*)\big[v(r,c^*)+V_*\big].$$
--   Here $f(r,c)[v(r,c)+V]$ abbreviates $\mathrm{pay}(r,c)+f(r,c)V$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Proposition 3, pp. 28-29

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, proof of Proposition 3, pp. 28-29: "V_* - V̄0 > D ≥ v(α,0) - v(α,c*), which implies c*-incentive compatibility since f is independent of c". -/
theorem proposition_3_ic_from_gap {R Y : Type*} (E : Env R Y) (cstar : E.C) (D : ℝ)
    (hsurv : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ E.resp (E.binary β cstar),
      E.surv r cstar = E.surv r E.zero ∧ 0 < E.surv r E.zero)
    (hD : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ E.resp (E.binary β cstar),
      E.pay r E.zero - E.pay r cstar ≤ E.surv r E.zero * D)
    (hgap : D < E.lowerStackelberg 1 - E.upperStatic 1) :
    E.StrictIC 1 cstar := by sorry

end ReputationExit
