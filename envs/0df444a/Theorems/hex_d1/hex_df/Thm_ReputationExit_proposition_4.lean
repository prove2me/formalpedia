-- Prove2me | Theorems.hex_d1.hex_df.Thm_ReputationExit_proposition_4
-- name    : ReputationExit.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:13.831628+00:00
-- url     : https://prove2.me/theorems/d1df9d69-f8fa-5ace-8715-23f05ab8e714
-- title:
--   Proposition 4 — chain-store thresholds
-- statement:
--   In the chain-store game with $\delta\in(0,1)$, $\varepsilon,\eta>0$, $1-\eta\ge2/3$ and $\varepsilon<\varepsilon_s$: Fight is the (unique) commitment action and the game is monotone. Moreover, (1) if $\varepsilon<\bar\varepsilon$, then for every prior $\mu_0(\omega_R)\in(0,1)$ Markov perfect equilibria exist and $\underline U^M=V^*=K$; (2) if $\bar\varepsilon<\varepsilon$, weak Fight-incentive compatibility fails and $\limsup_{\mu_0(\omega_R)\to1}|\underline U^M-V_*|>0$; (3) if $\varepsilon<\bar\varepsilon$, $\limsup_{\mu_0(\omega_R)\to1}\underline U\le\varepsilon(2+K)$.
--
--   Differences from the source:
--   - reading: "F is the commitment action" → the set of lower Stackelberg actions is {Fight}; reason: with C = {0,1} the proof (p. 34) shows F is Stackelberg iff K > V_0(eps), i.e. the maximizer is Fight
--   - encoding: the limsup clauses (2) and (3) → eventual/frequent bounds as in Theorem 1 and Proposition 3; reason: free of real limsup defaults
--   - encoding: payoff extrema U, Ubar, U^M, Ubar^M (inf/sup of equilibrium payoffs) → sInf/sSup of the computed equilibrium payoff set, with nonemptiness asserted where a value is claimed; reason: payoffs lie in [0, B(1-xi)/xi] under the standing assumptions, so the extrema are honest once the set is nonempty
--   - reading: public randomization device (p. 8) → not modeled; histories are (y_s, c_s)_{s<t} as printed; reason: Definition 1, footnote 13 and every statement use these histories; the equilibria constructed in the proofs (pp. 27-34) use continuation values attained by pure stationary profiles
--   - reading: consistency: (sigma^n, mu^n) -> (sigma, mu), sigma^n in the strong topology of Luo (2025), supp(P^sigma^n) = H → fully supported trembles of the rational type converging history-wise in action probabilities, with action-record Bayes posteriors converging history-wise to mu; reason: Luo (2025) is not available; on countable C pointwise convergence of masses is total-variation convergence at each history; footnote 9 reads histories as long-run action records, and signal likelihoods cancel in Bayes rule because both types face the same short-run play
-- source:
--   arXiv:2404.18884v8, Proposition 4, p. 18

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore

set_option autoImplicit false

namespace ReputationExit

open Filter Set Topology ChainStore

/-- Luo, arXiv:2404.18884v8, Proposition 4, p. 18 (the chain-store game). -/
theorem proposition_4 (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεs : ε < epsilonS δ η) :
    (game δ ε η).toEnv.stackelbergActions 1 = {fight δ ε η} ∧ (game δ ε η).Monotone ∧
    -- (1)
    (ε < epsilonBar δ η → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = (game δ ε η).toEnv.upperStackelberg 1 ∧
      (game δ ε η).toEnv.upperStackelberg 1 = K δ η) ∧
    -- (2)
    (epsilonBar δ η < ε →
      ¬ (game δ ε η).toEnv.WeakIC 1 (fight δ ε η) ∧
      ∃ κ > 0, ∃ᶠ p in 𝓝[<] (1 : ℝ),
        (game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p = ∅ ∨
          κ ≤ |(game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p -
            (game δ ε η).toEnv.lowerStackelberg 1|) ∧
    -- (3)
    (ε < epsilonBar δ η → ∀ ε' > ε * (2 + K δ η), ∀ᶠ p in 𝓝[<] (1 : ℝ),
      ((game δ ε η).toEnv.seqPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerSeq (fight δ ε η) 1 p < ε') := by sorry

end ReputationExit
