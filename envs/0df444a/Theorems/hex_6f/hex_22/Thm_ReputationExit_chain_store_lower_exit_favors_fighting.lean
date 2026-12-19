-- Prove2me | Theorems.hex_6f.hex_22.Thm_ReputationExit_chain_store_lower_exit_favors_fighting
-- name    : ReputationExit.chain_store_lower_exit_favors_fighting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:13:28.26998+00:00
-- url     : https://prove2.me/theorems/6f22d90c-eec0-51ae-ab75-68e1c7f49eb2
-- title:
--   Chain-store game: lowering survival after entry $\varepsilon$ makes Fight more attractive
-- statement:
--   Lower survival after entry makes deterrence more attractive in the chain-store game (Luo, *Reputation in the Shadow of Exit*, Section 4, p. 19).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities $\varepsilon$ after entry, $1-\eta$ after (Out, Fight) and $1-\eta/2$ after (Out, Accommodate). Assume $\eta>0$ and $1-\eta\ge\frac23$. For a survival-after-entry probability $\varepsilon\in(0,1)$ and a discount factor $d\in(0,1)$, let $c^*_d(\varepsilon)\subseteq\{0,1\}$ be the incumbent's lower Stackelberg actions, with $1$ = Fight and $0$ = Accommodate.
--
--   **Statement.** Let $0<\varepsilon'\le\varepsilon<1$ and $d\in(0,1)$. Then
--
--   1. if $1\in c^*_d(\varepsilon)$, then $1\in c^*_d(\varepsilon')$;
--   2. if $0\in c^*_d(\varepsilon')$, then $0\in c^*_d(\varepsilon)$.
--
--   In words, the source's first observation after Proposition 4 holds: lowering the survival probability after entry raises the cost of the Nash outcome (entry followed by accommodation) and makes fighting, i.e. building a reputation for toughness, more attractive at every level of patience.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 4, p. 19 (first of the three observations after Proposition 4); Tables 1-2, p. 18

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Section 4, p. 19 (first observation after Proposition 4): "lowering ε increases the cost of Nash equilibrium and makes reputation formation more attractive to the long-run player". In the chain-store game at any discount factor d: if Fight is a lower Stackelberg action at survival-after-entry ε, it is one at every ε' ≤ ε; if Accommodate is one at ε', it is one at every ε ≥ ε'. -/
theorem chain_store_lower_exit_favors_fighting (δ η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (ε ε' : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε' : ε' ∈ Set.Ioo (0 : ℝ) 1) (hle : ε' ≤ ε)
    (d : ℝ) (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 : ℝ) ∈ (game δ ε η).toEnv.stackelbergSet d →
        (1 : ℝ) ∈ (game δ ε' η).toEnv.stackelbergSet d) ∧
      ((0 : ℝ) ∈ (game δ ε' η).toEnv.stackelbergSet d →
        (0 : ℝ) ∈ (game δ ε η).toEnv.stackelbergSet d) := by sorry

end ReputationExit
