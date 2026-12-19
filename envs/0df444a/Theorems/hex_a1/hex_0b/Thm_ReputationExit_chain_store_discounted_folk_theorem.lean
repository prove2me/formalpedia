-- Prove2me | Theorems.hex_a1.hex_0b.Thm_ReputationExit_chain_store_discounted_folk_theorem
-- name    : ReputationExit.chain_store_discounted_folk_theorem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:44:31.824478+00:00
-- url     : https://prove2.me/theorems/a10bdfab-9255-5898-8c19-260a7b0c3c13
-- title:
--   Discounted chain-store folk theorem: for $\varepsilon<\bar\varepsilon$ and $d$ near $1$, $[V_0(d),V^*(d)]\subseteq[\underline U(d),\overline U(d)]$
-- statement:
--   For patient enough incumbents, the folk theorem of Proposition 1 holds in the discounted chain-store game whenever $\varepsilon<\bar\varepsilon$ (Luo, *Reputation in the Shadow of Exit*, Proposition 1, p. 12, at a fixed discount factor as in Supplemental Appendix B.3, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad\bar\varepsilon=1-\frac2K .
--   $$
--
--   The incumbent discounts future payoffs by a factor $d$, and the prior puts probability $1$ on the rational type, $\mu_0(\omega_R)=1$. Fix any commitment action $c^*$. Write $\underline U(d)$ and $\overline U(d)$ for the lowest and highest sequential equilibrium payoffs of the incumbent.
--
--   **Statement.** If $\varepsilon<\bar\varepsilon$, there is $\underline d<1$ such that for every $d\in(\underline d,1)$, sequential equilibria exist and
--
--   $$
--   \Big[\frac{2\varepsilon}{1-d\varepsilon},\;\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)}\Big]\subseteq[\underline U(d),\overline U(d)] .
--   $$
--
--   The endpoints are $V_0(d)$, the value of accommodating forever, and $V^*(d)$, the value of fighting forever. For $d$ close to $1$, the latter is the upper Stackelberg payoff. This is the discounted counterpart of the undiscounted chain-store folk theorem: once the incumbent is patient enough, the asymptotic incentive compatibility of Fight (Definition B.1) makes Proposition 1 applicable at each fixed $d$.
--
--   **Formalization Note.** `lowerSeq` and `upperSeq` at prior $1$ are the infimum and supremum of the set of sequential equilibrium payoffs of the platform model, at discount factor $d$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 1, p. 12; Supplemental Appendix B.3 (fixed discount factor, Definition B.1); Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Proposition 1, p. 12, at a fixed discount factor (Supplemental Appendix B.3), applied to the chain-store game of Section 4 (Tables 1-2, p. 18): if ε < ε̄ = 1 - 2/K, then for every discount factor d close enough to 1, the complete-information game (prior weight 1 on the rational type) has sequential equilibria and [V_0(d), V^*(d)] = [2ε/(1-dε), (1-η)(2-δ)/(1-d(1-η))] lies between the lowest and highest sequential equilibrium payoffs, for every commitment action. -/
theorem chain_store_discounted_folk_theorem (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) (cstar : (game δ ε η).toEnv.C) :
    ∃ dlow < 1, ∀ d ∈ Set.Ioo dlow 1,
      ((game δ ε η).toEnv.seqPayoffs cstar d 1).Nonempty ∧
      Set.Icc (2 * ε / (1 - d * ε)) ((1 - η) * (2 - δ) / (1 - d * (1 - η))) ⊆
        Set.Icc ((game δ ε η).toEnv.lowerSeq cstar d 1)
          ((game δ ε η).toEnv.upperSeq cstar d 1) := by sorry

end ReputationExit
