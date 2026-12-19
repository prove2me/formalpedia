-- Prove2me | Theorems.hex_ce.hex_94.Thm_ReputationExit_chain_store_asymptotic_ic
-- name    : ReputationExit.chain_store_asymptotic_ic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:14:24.296748+00:00
-- url     : https://prove2.me/theorems/ce946e69-2d13-5f77-9e18-9a06462dbc25
-- title:
--   Discounted chain-store game: Fight is asymptotically IC iff $\varepsilon<\bar\varepsilon$ (Definition B.1)
-- statement:
--   Asymptotic incentive compatibility of Fight in the discounted chain-store game (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.3, Definition B.1, p. 42; Section 4, p. 18; proof of Proposition 4, pp. 34–35).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, Table 2 survival probabilities with $\eta>0$, $1-\eta\ge\frac23$, and $0<\varepsilon<\varepsilon_s$. Here
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}\eta,\qquad \varepsilon_s=\frac K{K+2},\qquad \bar\varepsilon=1-\frac2K .
--   $$
--
--   The long-run player now discounts the future at rate $d\in(0,1)$. Following Definition B.1, a selection $c^*(d)$ *asymptotically satisfies strict (weak) incentive compatibility* if there is $\underline d<1$ such that for all $d\in(\underline d,1)$, all $\beta\in[0,1]$ and all $\alpha\in N(\beta c^*(d))$,
--
--   $$
--   f(\alpha,c^*)\big[v(\alpha,c^*)+d\,V_*(d)\big]\ >\ (\ge)\ f(\alpha,0)\big[v(\alpha,0)+d\,\bar V^0(d)\big].
--   $$
--
--   **Statement.** Take the constant selection $c^*(d)=F$ (Fight).
--
--   1. If $\varepsilon<\bar\varepsilon$, Fight asymptotically satisfies strict incentive compatibility.
--   2. If $\varepsilon>\bar\varepsilon$, Fight does not asymptotically satisfy weak incentive compatibility.
--
--   This is the discounted counterpart of the dichotomy in Proposition 4. Combined with Theorem 3 of the supplemental appendix, case 1 yields $\limsup_{d\to1}|\underline U^M(d)-V_*(d)|=0$ for the chain store with commitment type Fight. Case 2 is the failure of the hypothesis of that theorem; its converse applies in monotone games. The undiscounted thresholds $\bar\varepsilon$ and $\varepsilon_s$ thus remain the relevant ones as the incumbent becomes patient.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.3, Definition B.1 and Theorem 3, p. 42; Section 4, p. 18 (Tables 1-2, Proposition 4); Appendix, proof of Proposition 4, pp. 34-35 (In and Out constraints)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.3, Definition B.1, p. 42, applied to the chain-store game (Section 4 and proof of Proposition 4, pp. 18, 34-35): for ε ∈ (0, ε_s), if ε < ε̄ then Fight asymptotically satisfies strict incentive compatibility as the discount factor tends to 1, and if ε > ε̄ then Fight does not asymptotically satisfy weak incentive compatibility. -/
theorem chain_store_asymptotic_ic (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η)) :
    (ε < epsilonBar δ η → (game δ ε η).toEnv.AsymptoticStrictIC (fun _ => fight δ ε η)) ∧
    (epsilonBar δ η < ε → ¬ (game δ ε η).toEnv.AsymptoticWeakIC (fun _ => fight δ ε η)) := by sorry

end ReputationExit
