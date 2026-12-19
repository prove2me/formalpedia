-- Prove2me | Theorems.hex_66.hex_28.Thm_ReputationExit_chain_store_discounted_converse
-- name    : ReputationExit.chain_store_discounted_converse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:41:01.883456+00:00
-- url     : https://prove2.me/theorems/6628b69e-63c9-5558-9bd0-4a0c0a26ca42
-- title:
--   Discounted chain store, $\bar\varepsilon<\varepsilon<\min(\varepsilon_s,1-\frac{2-\eta}K)$: Markov payoffs stay below $V_*(d)$ as $(d,p)\to(1,1)$
-- statement:
--   When Fight is not incentive compatible, a discounting chain-store incumbent does not secure its Stackelberg payoff in Markov equilibrium, even when it is patient and almost surely rational. This is the discounted counterpart of Proposition 4 (2), obtained from the separating case of the converse of Theorem 3 (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.3, Theorem 3, p. 42; Section 4, Proposition 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad\varepsilon_s=\frac{K}{K+2},\qquad\bar\varepsilon=1-\frac2K .
--   $$
--
--   The incumbent discounts by $d$. The commitment type always fights, and the rational type has prior probability $p$. Write $\underline U^M(d,p)$ for the lowest Markov equilibrium payoff of the rational incumbent and
--
--   $$
--   V_*(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)}
--   $$
--
--   for the value of fighting forever.
--
--   **Statement.** Suppose
--
--   $$
--   \bar\varepsilon<\varepsilon<\varepsilon_s\qquad\text{and}\qquad\varepsilon<1-\frac{2-\eta}{K}.
--   $$
--
--   Then for $(d,p)$ arbitrarily close to $(1,1)$ from below (frequently in the product filter $d\to1^-$, $p\to1^-$), Markov equilibria exist and
--
--   $$
--   \underline U^M(d,p)\le V_*(d)-\frac14\Big(K-\frac{2\varepsilon}{1-\varepsilon}\Big).
--   $$
--
--   The gap is positive because $\varepsilon<\varepsilon_s$. Since $V_*(d)\to K$, this gives $\limsup|\underline U^M-V_*|>0$ in the joint limit, as in Proposition 4 (2) for the undiscounted game. The extra condition $\varepsilon<1-(2-\eta)/K$ ensures that the Stackelberg action is still enforceable against staying out (the second hypothesis of the separating case). It is implied by $\varepsilon<\varepsilon_s$ whenever $\varepsilon_s\le1-(2-\eta)/K$. The resulting window of $\varepsilon$ is nonempty, because $1-(2-\eta)/K>\bar\varepsilon$ and $\varepsilon_s>\bar\varepsilon$.
--
--   **Formalization Note.** `lowerMarkov (fight δ ε η) q.1 q.2` is the infimum of Markov equilibrium payoffs at discount factor `q.1` and prior `q.2`. The conclusion holds frequently in `𝓝[<] 1 ×ˢ 𝓝[<] 1`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.3, Theorem 3 (converse), p. 42, with the separating case of the proof of Theorem 1 (converse), p. 32; Section 4, Proposition 4 (2), p. 18 (Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore Filter Topology

/-- Luo, arXiv:2404.18884v8, Theorem 3 (converse), p. 42, separating case, applied to the chain-store game of Section 4 (Tables 1-2, p. 18); discounted counterpart of Proposition 4 (2): if ε̄ < ε < ε_s and moreover ε < 1 - (2-η)/K, then along discount factors d → 1⁻ and priors p → 1⁻ (frequently in the product filter) Markov equilibria exist and the lowest Markov payoff stays at least (K - 2ε/(1-ε))/4 below the Stackelberg payoff V_*(d) = (1-η)(2-δ)/(1-d(1-η)). -/
theorem chain_store_discounted_converse (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : epsilonBar δ η < ε) (hεs : ε < epsilonS δ η)
    (hout : ε < 1 - (2 - η) / K δ η) :
    ∃ᶠ q in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) q.1 q.2).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) q.1 q.2 ≤
        (1 - η) * (2 - δ) / (1 - q.1 * (1 - η)) - (K δ η - 2 * ε / (1 - ε)) / 4 := by sorry

end ReputationExit
