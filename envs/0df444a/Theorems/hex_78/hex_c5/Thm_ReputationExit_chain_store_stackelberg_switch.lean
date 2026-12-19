-- Prove2me | Theorems.hex_78.hex_c5.Thm_ReputationExit_chain_store_stackelberg_switch
-- name    : ReputationExit.chain_store_stackelberg_switch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:28:51.909991+00:00
-- url     : https://prove2.me/theorems/78c51e67-bf49-5029-93e6-c755b1232ad6
-- title:
--   Discounted chain-store game: $c^*(d)$ jumps from Accommodate to Fight at $\hat d$, and $\hat d<1\iff\varepsilon<\varepsilon_s$
-- statement:
--   In the discounted chain-store game, the incumbent's Stackelberg action switches from Accommodate to Fight at an explicit discount factor, and the switch happens before the patient limit exactly when $\varepsilon<\varepsilon_s$ (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.2, pp. 39–41; Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\eta>0$, $1-\eta\ge\frac23$, and $\varepsilon\in(0,1)$. Here $K=\frac{(1-\eta)(2-\delta)}\eta$ and $\varepsilon_s=\frac K{K+2}$. For a discount factor $d$, $c^*(d)\subseteq\{0,1\}$ is the set of lower Stackelberg actions; $0$ is Accommodate and $1$ is Fight. Define
--
--   $$
--   \hat d=\frac{2\varepsilon-(1-\eta)(2-\delta)}{\varepsilon\,\delta\,(1-\eta)} .
--   $$
--
--   **Statement.**
--
--   1. $\hat d<1$ if and only if $\varepsilon<\varepsilon_s$.
--   2. $\hat d>0$ if and only if $\varepsilon>\frac{(1-\eta)(2-\delta)}2$.
--   3. For every $d\in(0,1)$:
--   $$
--   c^*(d)=\begin{cases}\{0\} & d<\hat d,\\ \{0,1\} & d=\hat d,\\ \{1\} & d>\hat d.\end{cases}
--   $$
--
--   Proposition B.1 says $c^*(d)$ increases with patience in the strong set order. Here the comparative static is a single jump from accommodation to fighting at $\hat d$. When $\frac{(1-\eta)(2-\delta)}2<\varepsilon<\varepsilon_s$, the jump lies strictly inside $(0,1)$: an impatient incumbent accommodates and a patient one fights. This is the paper's remark that longer-lived firms care more about deterring entrants. The threshold $\varepsilon_s$ of Proposition 4 is exactly the value of $\varepsilon$ at which $\hat d$ reaches $1$.
--
--   **Formalization Note.** The switching point $\hat d$ is written out explicitly in the Lean statement.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.2, definition of c*(δ) and Proposition B.1, p. 39, discussion p. 41 (longer-lived firms); Section 4, p. 18 (Tables 1-2, ε_s)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.2, Proposition B.1 and its discussion, pp. 39-41 ("longer-lived firms care more about ensuring entrants are deterred"), in the chain-store game (Section 4, p. 18): with d̂ = (2ε - (1-η)(2-δ))/(εδ(1-η)), the lower Stackelberg set c*(d) is {0} (Accommodate) for d < d̂, {0,1} at d = d̂ and {1} (Fight) for d > d̂; moreover d̂ < 1 iff ε < ε_s, and d̂ > 0 iff ε > (1-η)(2-δ)/2. -/
theorem chain_store_stackelberg_switch (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (((2 * ε - (1 - η) * (2 - δ)) / (ε * δ * (1 - η))) < 1 ↔ ε < epsilonS δ η) ∧
    (0 < ((2 * ε - (1 - η) * (2 - δ)) / (ε * δ * (1 - η))) ↔ (1 - η) * (2 - δ) / 2 < ε) ∧
    ∀ d ∈ Set.Ioo (0 : ℝ) 1,
      (d < ((2 * ε - (1 - η) * (2 - δ)) / (ε * δ * (1 - η))) → (game δ ε η).toEnv.stackelbergSet d = {0}) ∧
      (d = ((2 * ε - (1 - η) * (2 - δ)) / (ε * δ * (1 - η))) → (game δ ε η).toEnv.stackelbergSet d = {0, 1}) ∧
      (((2 * ε - (1 - η) * (2 - δ)) / (ε * δ * (1 - η))) < d → (game δ ε η).toEnv.stackelbergSet d = {1}) := by sorry

end ReputationExit
