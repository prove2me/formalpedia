-- Prove2me | Theorems.hex_51.hex_bf.Thm_ReputationExit_chain_store_fixed_patience_refinement_comparison
-- name    : ReputationExit.chain_store_fixed_patience_refinement_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:16:21.708216+00:00
-- url     : https://prove2.me/theorems/51bfe393-f504-54d2-bc61-d947a79b11b7
-- title:
--   Chain store at a fixed discount factor: sequential payoffs span $[V_0(d),PF(d)]$, Markov payoffs select $PF(d)$
-- statement:
--   This compares the sequential and Markov predictions for the chain-store incumbent at a fixed discount factor. Under complete information, sequential equilibria support every payoff from the static value up to the commitment value. With any reputational uncertainty, the Markov refinement selects the commitment value (Luo, *Reputation in the Shadow of Exit*, Introduction, pp. 3–4, Proposition 1, p. 12, and Theorem 1, pp. 14–17, at a fixed discount factor as in Appendix B.3, in the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. The incumbent discounts at $d\in(0,1]$. Write
--   $$
--   V_0(d)=\frac{2\varepsilon}{1-d\varepsilon},\qquad PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)} .
--   $$
--   Let $c^*$ be any commitment action. For prior $p$ on the rational type, $\underline U(p)$ and $\overline U(p)$ are the lowest and highest sequential equilibrium payoffs of the rational type, and $\underline U^M(p)$ is the lowest Markov equilibrium payoff with commitment action Fight.
--
--   **Statement.** Suppose Fight is strictly incentive compatible at $d$, that is,
--   $$
--   V_0(d)<d\varepsilon\,PF(d)\qquad\text{and}\qquad (2-\eta)+d\Big(1-\frac\eta2\Big)V_0(d)<PF(d).
--   $$
--   Then:
--
--   1. under complete information ($p=1$), sequential equilibria exist, and
--   $$
--   [V_0(d),PF(d)]\subseteq\big[\underline U(1),\overline U(1)\big];
--   $$
--   2. for every prior $p\in(0,1)$, $\underline U^M(p)=PF(d)$.
--
--   Sequential equilibrium alone therefore cannot rule out the static payoff $V_0(d)$, even with no uncertainty about the incumbent's type. A vanishing probability of commitment, combined with the Markov restriction, pins the payoff at the top of this range.
--
--   **Formalization Note.** `seqPayoffs cstar d 1`, `lowerSeq` and `upperSeq` are the set, infimum and supremum of sequential equilibrium payoffs at prior $1$. `lowerMarkov (fight δ ε η) d p` is $\underline U^M(p)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Introduction, pp. 3-4; Proposition 1, p. 12; Theorem 1, pp. 14-17; Appendix B.3, p. 42; Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Introduction pp. 3-4 and p. 15 (comparison of sequential and Markov predictions), Proposition 1 (p. 12) and Theorem 1 (pp. 14-17) at a fixed discount factor (Appendix B.3), in the chain-store game of Section 4 (Tables 1-2, p. 18): at d ∈ (0,1] where Fight is strictly incentive compatible, every payoff in [2ε/(1-dε), PF(d)] lies between the lowest and highest sequential equilibrium payoffs under complete information, while the lowest Markov payoff at every prior p ∈ (0,1) equals PF(d). -/
theorem chain_store_fixed_patience_refinement_comparison (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hin : 2 * ε / (1 - d * ε) < d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))
    (hout : (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) <
      (1 - η) * (2 - δ) / (1 - d * (1 - η)))
    (cstar : (game δ ε η).toEnv.C) :
    ((game δ ε η).toEnv.seqPayoffs cstar d 1).Nonempty ∧
      Set.Icc (2 * ε / (1 - d * ε)) ((1 - η) * (2 - δ) / (1 - d * (1 - η))) ⊆
        Set.Icc ((game δ ε η).toEnv.lowerSeq cstar d 1)
          ((game δ ε η).toEnv.upperSeq cstar d 1) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p =
        (1 - η) * (2 - δ) / (1 - d * (1 - η)) := by sorry

end ReputationExit
