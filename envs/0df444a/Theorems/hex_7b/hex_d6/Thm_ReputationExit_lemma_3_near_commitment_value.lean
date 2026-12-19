-- Prove2me | Theorems.hex_7b.hex_d6.Thm_ReputationExit_lemma_3_near_commitment_value
-- name    : ReputationExit.lemma_3_near_commitment_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:09:58.051463+00:00
-- url     : https://prove2.me/theorems/7bd68b83-4d41-5845-8917-57a850549fb5
-- title:
--   Lemma 3 proof: near-commitment beliefs give nearly $V_*$, i.e. $V_*(\eta)\to V_*$
-- statement:
--   This is the first preliminary remark in the **proof of Lemma 3** of Luo, *Reputation in the Shadow of Exit* (Appendix, p. 30): "define $N_\eta=\bigcup_{\beta\in[1-\eta,1]}N(\beta c^*)$ and $V_*(\eta)=\min_{\alpha\in N_\eta}\frac{f(\alpha,c^*)v(\alpha,c^*)}{1-f(\alpha,c^*)}$. Then by compactness of the graph of $N$ and upper hemicontinuity, one has that $V_*(\eta)\to V_*$ as $\eta\to0$."
--
--   Let $G$ be a stage game satisfying the standing assumptions of the model, with nonempty action sets:
--
--   - the short-run action spaces are compact metrizable;
--   - $u$, $v$ and $f$ are continuous;
--   - $v\ge0$ is bounded;
--   - $0<f\le1-\xi$.
--
--   Mixed profiles carry the weak topology, under which the space $\Delta(A)$ of mixed profiles is compact. Let $c^*\neq0$ be a commitment action, and for $\beta\in[0,1]$ let $\beta c^*$ be the lottery playing $c^*$ with probability $\beta$ and $0$ otherwise. Suppose $c^*$ is a lower Stackelberg action without discounting, so that $V_*=\min_{\alpha\in N(c^*)}\mathrm{rv}(\alpha,c^*)$, where
--   $$\mathrm{rv}(\alpha,c)=\frac{f(\alpha,c)v(\alpha,c)}{1-f(\alpha,c)}.$$
--
--   Then for every $\varepsilon>0$ there is $\eta>0$ such that
--   $$\mathrm{rv}(\alpha,c^*)\ge V_*-\varepsilon$$
--   for every $\beta\in[1-\eta,1]$ and every $\alpha\in N(\beta c^*)$. In the source's notation, $V_*(\eta)\ge V_*-\varepsilon$; together with the trivial bound $V_*(\eta)\le V_*$ (since $N(c^*)\subseteq N_\eta$), this is $V_*(\eta)\to V_*$.
--
--   The statement says that when short-run players are almost sure they face the commitment type, committing to $c^*$ is worth almost the Stackelberg payoff, whichever best response they use.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Lemma 3, p. 30 (first preliminary remark)

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, proof of Lemma 3, p. 30: "V_*(η) → V_* as η → 0". -/
theorem lemma_3_near_commitment_value {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    [∀ i, Nonempty (A i)]
    (G : StageGame n A Y) (hG : G.Standing) (cstar : G.toEnv.C)
    (hcs : cstar ≠ G.toEnv.zero) (hst : G.toEnv.IsLowerStackelbergAction 1 cstar)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ β ∈ Set.Icc (0 : ℝ) 1, 1 - η ≤ β → ∀ r ∈ G.toEnv.resp (G.toEnv.binary β cstar),
      G.toEnv.lowerStackelberg 1 - ε ≤ G.toEnv.repeatedValue 1 r cstar := by sorry

end ReputationExit
