-- Prove2me | Theorems.hex_a3.hex_35.Thm_ReputationExit_lemma_3_uniform_ic_margin
-- name    : ReputationExit.lemma_3_uniform_ic_margin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:07:21.450574+00:00
-- url     : https://prove2.me/theorems/a335ab6c-9a3e-5039-bb92-4273a4dbaaa6
-- title:
--   Lemma 3 proof: strict $c^*$-incentive compatibility holds with a uniform margin $\varepsilon>0$
-- statement:
--   This is the second preliminary remark in the **proof of Lemma 3** of Luo, *Reputation in the Shadow of Exit* (Appendix, p. 30): "under Assumption 2, there exists $\varepsilon>0$ such that
--   $$f(\alpha,c^*)[v(\alpha,c^*)+V_*]\ge f(\alpha,0)[v(\alpha,0)+\bar V_0]+\varepsilon\quad\text{for all }\alpha\in\bigcup_{\beta\in[0,1]}N(\beta c^*),$$
--   where we use the strictness of $c^*$-incentive compatibility."
--
--   Let $G$ be a stage game satisfying the standing assumptions of the model, with nonempty action sets:
--
--   - the short-run action spaces are compact metrizable;
--   - $u$, $v$ and $f$ are continuous;
--   - $v\ge0$ is bounded;
--   - $0<f\le1-\xi$.
--
--   Let $c^*\neq0$ be a commitment action, and suppose strict $c^*$ incentive compatibility (Assumption 2) holds without discounting. That is, for every $\beta\in[0,1]$ and every short-run best response $\alpha\in N(\beta c^*)$ to the lottery $\beta c^*$,
--   $$f(\alpha,0)\big[v(\alpha,0)+\bar V_0\big]<f(\alpha,c^*)\big[v(\alpha,c^*)+V_*\big].$$
--   Then the inequality holds with a uniform margin: there is $\varepsilon>0$ such that for all $\beta\in[0,1]$ and all $\alpha\in N(\beta c^*)$,
--   $$f(\alpha,0)\big[v(\alpha,0)+\bar V_0\big]+\varepsilon\le f(\alpha,c^*)\big[v(\alpha,c^*)+V_*\big].$$
--
--   Here $f(\alpha,c)[v(\alpha,c)+V]$ abbreviates $\mathbb E_\alpha[f v]+\mathbb E_\alpha[f]\,V$. The margin is what lets the proof of Lemma 3 absorb the approximation errors $|V_*-V_*(\eta)|<\varepsilon$ and rule out mixing at clean histories.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Lemma 3, p. 30 (second preliminary remark)

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, proof of Lemma 3, p. 30, second preliminary remark: under Assumption 2 there is ε > 0 with f(α,c*)[v(α,c*)+V_*] ≥ f(α,0)[v(α,0)+V̄0] + ε for all α ∈ ⋃_β N(βc*). -/
theorem lemma_3_uniform_ic_margin {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    [∀ i, Nonempty (A i)]
    (G : StageGame n A Y) (hG : G.Standing) (cstar : G.toEnv.C) (hcs : cstar ≠ G.toEnv.zero)
    (hIC : G.toEnv.StrictIC 1 cstar) :
    ∃ ε > 0, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ G.toEnv.resp (G.toEnv.binary β cstar),
      G.toEnv.pay r G.toEnv.zero + G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic 1 + ε ≤
        G.toEnv.pay r cstar + G.toEnv.surv r cstar * G.toEnv.lowerStackelberg 1 := by sorry

end ReputationExit
