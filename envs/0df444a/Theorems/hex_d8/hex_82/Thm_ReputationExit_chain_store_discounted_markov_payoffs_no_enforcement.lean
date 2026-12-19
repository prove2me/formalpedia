-- Prove2me | Theorems.hex_d8.hex_82.Thm_ReputationExit_chain_store_discounted_markov_payoffs_no_enforcement
-- name    : ReputationExit.chain_store_discounted_markov_payoffs_no_enforcement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:30:33.694646+00:00
-- url     : https://prove2.me/theorems/d8827faa-66e3-5f55-9e20-4968849407bb
-- title:
--   Discounted chain store without enforcement: Markov payoffs lie between $V_0(d)$ and the one-shot deviation value
-- statement:
--   At any discount factor at which Fight cannot be enforced even when entrants stay out, the chain-store incumbent's Markov equilibrium payoffs are pinned down explicitly. Reputation is worth at most one period of deterred entry (Luo, *Reputation in the Shadow of Exit*, proof of Theorem 1 (converse), third case, pp. 33–34, discounted form of Appendix B.3, p. 42, in the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. The incumbent discounts at rate $d\in(0,1]$, and the commitment type always fights. Write
--   $$
--   V_0(d)=\frac{2\varepsilon}{1-d\varepsilon},\qquad PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)},\qquad D(d)=(2-\eta)+d\Big(1-\frac\eta2\Big)V_0(d),
--   $$
--   for the values of accommodating forever, of fighting forever while entrants stay out, and of accommodating once while entrants stay out and then accommodating forever. For a prior $p\in(0,1)$ on the rational type, $\mathcal M_d(p)$ is the set of rational-type payoffs of Markov perfect equilibria at discount factor $d$.
--
--   **Statement.** Suppose $PF(d)<D(d)$. Then for every $p\in(0,1)$:
--
--   1. every $v\in\mathcal M_d(p)$ lies in the closed interval with endpoints $V_0(d)$ and $D(d)$;
--   2. if $p<\frac12$, then every $v\in\mathcal M_d(p)$ equals $D(d)$.
--
--   The hypothesis $PF(d)<D(d)$ says that a one-period deviation from Fight to Accommodate, against entrants who stay out, beats fighting forever. When it holds, reputation buys at most one period of deterrence. If the commitment type is more likely than not, the first entrant stays out and the rational type collects that period. At $d=1$ this is the undiscounted statement with endpoints $\frac{2\varepsilon}{1-\varepsilon}$ and $\frac{2-\eta}{1-\varepsilon}$.
--
--   **Formalization Note.** `markovPayoffs (fight δ ε η) d p` is $\mathcal M_d(p)$. `Set.uIcc a b` is the closed interval between $a$ and $b$ in either order.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1 (converse), p. 15, and its proof, third case, pp. 33-34; Appendix B.3, Theorem 3, p. 42; Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), third case, pp. 33-34, in the discounted form of Appendix B.3 (p. 42), applied to the chain-store game of Section 4 (Tables 1-2, p. 18): at a discount factor d ∈ (0,1] at which Fight is not enforceable against staying out, every Markov equilibrium payoff lies between 2ε/(1-dε) and (2-η) + d(1-η/2)·2ε/(1-dε), with equality to the latter when p < 1/2. -/
theorem chain_store_discounted_markov_payoffs_no_enforcement (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hfail : (1 - η) * (2 - δ) / (1 - d * (1 - η)) <
      (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p ⊆
        Set.uIcc (2 * ε / (1 - d * ε)) ((2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε))) ∧
      (p < 1 / 2 → (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p ⊆
        {(2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε))}) := by sorry

end ReputationExit
