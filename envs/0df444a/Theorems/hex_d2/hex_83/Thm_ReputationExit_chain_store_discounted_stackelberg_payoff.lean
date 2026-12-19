-- Prove2me | Theorems.hex_d2.hex_83.Thm_ReputationExit_chain_store_discounted_stackelberg_payoff
-- name    : ReputationExit.chain_store_discounted_stackelberg_payoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:38:53.729742+00:00
-- url     : https://prove2.me/theorems/d283f063-d391-55eb-b25a-bd792343cb59
-- title:
--   Chain-store game: discounted Stackelberg payoff $V^*(d)$ in closed form, with $V^*(d)\to K$ as $d\to1$
-- statement:
--   The discounted Stackelberg payoff of the chain-store game and its patient limit (Luo, *Reputation in the Shadow of Exit*, Section 4, p. 18; Supplemental Appendix B).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities $\varepsilon$, $1-\eta$, $1-\eta/2$. Assume $\eta>0$, $1-\eta\ge\frac23$ and $0<\varepsilon<\varepsilon_s=\frac{K}{K+2}$, where $K=\frac{(1-\eta)(2-\delta)}{\eta}$. For a discount factor $d$, let
--
--   $$
--   V^*(d)=\max_{c\in\{0,1\}}\ \min_{a\in N(c)}\frac{f(a,c)\,v(a,c)}{1-d\,f(a,c)}
--   $$
--
--   be the incumbent's lower Stackelberg payoff.
--
--   **Statement.**
--
--   1. For every $d$,
--   $$
--   V^*(d)=\max\Big(\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)},\ \frac{2\varepsilon}{1-d\varepsilon}\Big).
--   $$
--   2. $V^*(1)=K$.
--   3. $V^*(d)\to K$ as $d\to1^-$.
--
--   The first term is the value of committing to Fight, which deters entry; the second is the value of Accommodating, which invites entry. Proposition 4 identifies $K$ as the Stackelberg payoff of the undiscounted game when $\varepsilon<\varepsilon_s$. This result shows that $K$ is also the limit of the discounted Stackelberg payoffs, so the undiscounted benchmark is the patient limit of the discounted game of the supplemental appendix.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 4, p. 18 (Tables 1-2, Proposition 4); Supplemental Appendix B, pp. 38-41 (discounted repeated game, Stackelberg actions at rate δ)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open ChainStore Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 4, p. 18 (Proposition 4: "V* = K") and Supplemental Appendix B (discounted repeated game): in the chain-store game with ε ∈ (0, ε_s), the incumbent's lower Stackelberg payoff at discount factor d is max((1-η)(2-δ)/(1-d(1-η)), 2ε/(1-dε)); it equals K at d = 1 and converges to K as d → 1⁻. -/
theorem chain_store_discounted_stackelberg_payoff (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η)) :
    (∀ d : ℝ, (game δ ε η).toEnv.lowerStackelberg d =
      max ((1 - η) * (2 - δ) / (1 - d * (1 - η))) (2 * ε / (1 - d * ε))) ∧
    (game δ ε η).toEnv.lowerStackelberg 1 = K δ η ∧
    Tendsto (fun d => (game δ ε η).toEnv.lowerStackelberg d) (𝓝[<] 1) (𝓝 (K δ η)) := by sorry

end ReputationExit
