-- Prove2me | Theorems.hex_74.hex_43.Thm_ReputationExit_chain_store_assumption_4
-- name    : ReputationExit.chain_store_assumption_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:09:46.060743+00:00
-- url     : https://prove2.me/theorems/7443aa4f-7fbb-597e-b216-5fcdd287ef4d
-- title:
--   Chain-store game: Assumption 4 (single-valued worst reply, increasing $f^*$) holds iff $\varepsilon<1-\eta$
-- statement:
--   The chain-store game satisfies Assumption 4, the hypothesis of the Patience Effect, exactly when survival after entry is lower than survival after a deterred entry under Fight (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.2, Assumption 4, p. 39; Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4 with actions Accommodate $A$ ($c=0$) and Fight $F$ ($c=1$): Table 1 payoffs with parameter $\delta$, and Table 2 survival probabilities $f(\mathrm{In},\cdot)=\varepsilon$, $f(\mathrm{Out},F)=1-\eta$, $f(\mathrm{Out},A)=1-\eta/2$. Assumption 4 asks that, at every discount factor $d\in(0,1)$:
--
--   - the worst Nash reply $a(c)=\arg\min_{\alpha\in N(c)}\sum_t d^t f(\alpha,c)^{t+1}v(\alpha,c)$ is single-valued for each $c$;
--   - the induced survival probability $f^*(c)=f(a(c),c)$ is strictly increasing in $c$.
--
--   **Statement.**
--
--   1. The chain-store game satisfies Assumption 4 if and only if $\varepsilon<1-\eta$.
--   2. In particular, Assumption 4 holds whenever $\delta\in(0,1)$, $\eta>0$, $1-\eta\ge\frac23$ and $\varepsilon<\varepsilon_s=\frac K{K+2}$ with $K=\frac{(1-\eta)(2-\delta)}\eta$, i.e. under the hypotheses of Proposition 4.
--
--   The entrant's unique best reply to Accommodate is In, which gives $f^*(A)=\varepsilon$. Its unique best reply to Fight is Out, which gives $f^*(F)=1-\eta$. So Assumption 4 reduces to $\varepsilon<1-\eta$. The proof of Proposition 4 (p. 34) notes that $\varepsilon_s<1-\eta$. Proposition B.1 therefore applies to the chain store: longer-lived firms care more about deterring entrants (p. 41).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.2, Assumption 4 and Proposition B.1, p. 39; Section 4, p. 18 (Tables 1-2); Appendix, proof of Proposition 4, p. 34 (ε_s < 1 - η); p. 41 (longer-lived firms)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.2, Assumption 4, p. 39, applied to the chain-store game of Section 4 (Tables 1-2, p. 18): the worst Nash reply is single-valued (In after Accommodate, Out after Fight) and f*(c) is strictly increasing iff ε < 1 - η; in particular Assumption 4 holds under the hypotheses of Proposition 4, since ε_s < 1 - η (proof of Proposition 4, p. 34). -/
theorem chain_store_assumption_4 (δ ε η : ℝ) :
    ((game δ ε η).toEnv.Assumption4 ↔ ε < 1 - η) ∧
    (δ ∈ Set.Ioo (0 : ℝ) 1 → 0 < η → 2 / 3 ≤ 1 - η → ε < epsilonS δ η →
      (game δ ε η).toEnv.Assumption4) := by sorry

end ReputationExit
