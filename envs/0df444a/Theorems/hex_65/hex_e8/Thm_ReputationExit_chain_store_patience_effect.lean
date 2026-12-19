-- Prove2me | Theorems.hex_65.hex_e8.Thm_ReputationExit_chain_store_patience_effect
-- name    : ReputationExit.chain_store_patience_effect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:02:34.312589+00:00
-- url     : https://prove2.me/theorems/65e867bb-d88d-5885-bbef-cade1aae47b7
-- title:
--   Chain-store game: the incumbent's Stackelberg set increases with patience
-- statement:
--   The patience effect for the chain-store game with exit: longer-lived incumbents care more about deterring entry (Luo, *Reputation in the Shadow of Exit*, Appendix B.2, p. 41; Section 4, p. 18).
--
--   **Setting.** In the chain-store game of Section 4, an entrant chooses In or Out, and the incumbent chooses Fight ($F$, action $1$) or Accommodate ($A$, action $0$). Payoffs are given by Table 1 with parameter $\delta\in(0,1)$; for example, the incumbent earns $2-\delta$ when it fights an entrant who stayed out. The incumbent survives with probability $\varepsilon$ after entry, $1-\eta$ after (Out, $F$) and $1-\eta/2$ after (Out, $A$) (Table 2). Assume $\eta>0$, $1-\eta\ge\frac23$ and $0<\varepsilon<\varepsilon_s$, where
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad \varepsilon_s=\frac{K}{K+2},
--   $$
--
--   as in Proposition 4.
--
--   The incumbent discounts the future at rate $d\in(0,1)$, and its lower Stackelberg set $c^*_d\subseteq\{0,1\}$ consists of the maximizers of
--
--   $$
--   \min_{a\in N(c)}\frac{f(a,c)\,v(a,c)}{1-d\,f(a,c)}.
--   $$
--
--   **Statement.** For $0<d_1\le d_2<1$,
--
--   $$
--   c^*_{d_1}\le_{\mathrm{sso}}c^*_{d_2}.
--   $$
--
--   In particular, if fighting is optimal for an incumbent with discount factor $d_1$, it is optimal for every more patient incumbent, and if accommodating is optimal at $d_2$, it is optimal at every $d_1\le d_2$.
--
--   This is the chain-store instance of the observation after Proposition B.1 that "longer-lived firms care more about ensuring entrants are deterred". Fighting deters entry and so raises the survival probability from $\varepsilon$ to $1-\eta$, and a more patient incumbent values survival more.
--
--   **Formalization Note.** The parameter $\delta$ of Table 1 is part of the stage game and is distinct from the discount factor $d$ in the repeated value.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix B.2, p. 41 (paragraph after Proposition B.1: "longer-lived firms care more about ensuring entrants are deterred"); Section 4, p. 18 (Tables 1-2, Proposition 4)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Appendix B.2, p. 41: "longer-lived firms care more about ensuring entrants are deterred". Proposition B.1 for the chain-store game of Section 4 (Tables 1-2, p. 18) in the range ε ∈ (0, ε_s) of Proposition 4: the incumbent's lower Stackelberg set at discount factor d is increasing in d in the strong set order. Here δ is the payoff parameter of Table 1, not the discount factor. -/
theorem chain_store_patience_effect (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η)) :
    ∀ d₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ d₂ ∈ Set.Ioo (0 : ℝ) 1, d₁ ≤ d₂ →
      StrongSetLE ((game δ ε η).toEnv.stackelbergSet d₁)
        ((game δ ε η).toEnv.stackelbergSet d₂) := by sorry

end ReputationExit
