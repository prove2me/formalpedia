-- Prove2me | Theorems.hex_54.hex_c6.Thm_ReputationExit_chain_store_fixed_patience_comparative_statics
-- name    : ReputationExit.chain_store_fixed_patience_comparative_statics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:01:50.295019+00:00
-- url     : https://prove2.me/theorems/54c63dcb-794d-5643-ae03-79a4f5f65eb0
-- title:
--   Chain store at fixed $d$: lowering $\delta$ or $\eta$ raises $PF(d)$, $\bar\varepsilon(d)$ and $\hat\varepsilon(d)$, so Fight-IC persists
-- statement:
--   At any fixed discount factor, a smaller cost of fighting a deterred entrant or a smaller exit risk after deterrence makes commitment to Fight both more valuable and easier to sustain (Luo, *Reputation in the Shadow of Exit*, Proposition 4, p. 18, and its proof, pp. 34-35, in the discounted form of Appendix B.3, p. 42).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, where the incumbent earns $2-\delta$ from fighting when the entrant stays out. Table 2 gives survival probabilities $\varepsilon$ after entry and $1-\eta$ (Fight) or $1-\frac\eta2$ (Accommodate) after staying out, with $\eta>0$ and $1-\eta\ge\frac23$. For a discount factor $d\in(0,1]$ write
--   $$
--   PF_d(\delta,\eta)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)},\quad \bar\varepsilon_d(\delta,\eta)=\frac1d\Big(1-\frac{2}{d\,PF_d}\Big),\quad \hat\varepsilon_d(\delta,\eta)=\frac1d\Big(1-\frac{2-\eta}{PF_d}\Big).
--   $$
--   Here $PF_d$ is the discounted payoff of always fighting while entrants stay out, $\bar\varepsilon_d$ is the threshold for Fight-incentive compatibility, and $\hat\varepsilon_d$ is the threshold above which Fight is not enforceable against staying out.
--
--   **Statement.** Let $d\in(0,1]$, $\delta,\delta'\in(0,1)$ with $\delta'\le\delta$, and $0<\eta'\le\eta$ with $1-\eta\ge\frac23$. Then:
--
--   1. $PF_d(\delta,\eta)\le PF_d(\delta',\eta')$;
--   2. $\bar\varepsilon_d(\delta,\eta)\le\bar\varepsilon_d(\delta',\eta')$;
--   3. $\hat\varepsilon_d(\delta,\eta)\le\hat\varepsilon_d(\delta',\eta')$;
--   4. for every $\varepsilon\in(0,1)$ with $\frac{2\varepsilon}{1-d\varepsilon}\le PF_d(\delta,\eta)$ (Fight is a Stackelberg action at $d$):
--      - $\frac{2\varepsilon}{1-d\varepsilon}\le PF_d(\delta',\eta')$;
--      - strict Fight-incentive compatibility at $d$ for $(\delta,\varepsilon,\eta)$ implies it for $(\delta',\varepsilon,\eta')$;
--      - the same holds for weak Fight-incentive compatibility.
--
--   This is the fixed-patience counterpart of the comparative statics of $K$, $\varepsilon_s$ and $\bar\varepsilon$ at $d=1$. Item 3 says that raising $\delta$ or $\eta$ can only enlarge the range of $\varepsilon$ in which Fight cannot be enforced.
--
--   **Formalization Note.** `StrictIC d (fight δ ε η)` and `WeakIC d (fight δ ε η)` are strict and weak $c^*$-incentive compatibility (Definition 2, p. 10) at discount factor $d$, with commitment action Fight. All thresholds are written inline.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 4, p. 18 (Tables 1-2); proof of Proposition 4, pp. 34-35; Supplemental Appendix B.3, p. 42 (discounted version); Definition 2, p. 10

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Proposition 4 (p. 18) and its proof (pp. 34-35) at a fixed discount factor (Appendix B.3, p. 42), for the chain-store game of Section 4 (Tables 1-2, p. 18): at any d ∈ (0,1], lowering the payoff parameter δ and the exit parameter η weakly raises PF(d) = (1-η)(2-δ)/(1-d(1-η)), the IC threshold ε̄(d) = (1 - 2/(d PF(d)))/d and the no-enforcement threshold ε̂(d) = (1 - (2-η)/PF(d))/d; hence it preserves the Stackelberg condition 2ε/(1-dε) ≤ PF(d) and strict and weak Fight-incentive compatibility at d. -/
theorem chain_store_fixed_patience_comparative_statics (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1) (δ δ' η η' : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1) (hη' : 0 < η') (hηη : η' ≤ η) (hη3 : (2 : ℝ) / 3 ≤ 1 - η)
    (hδδ : δ' ≤ δ) :
    (1 - η) * (2 - δ) / (1 - d * (1 - η)) ≤ (1 - η') * (2 - δ') / (1 - d * (1 - η')) ∧
    (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d ≤
      (1 - 2 / (d * ((1 - η') * (2 - δ') / (1 - d * (1 - η'))))) / d ∧
    (1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d ≤
      (1 - (2 - η') / ((1 - η') * (2 - δ') / (1 - d * (1 - η')))) / d ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η)) →
      2 * ε / (1 - d * ε) ≤ (1 - η') * (2 - δ') / (1 - d * (1 - η')) ∧
      ((game δ ε η).toEnv.StrictIC d (fight δ ε η) →
        (game δ' ε η').toEnv.StrictIC d (fight δ' ε η')) ∧
      ((game δ ε η).toEnv.WeakIC d (fight δ ε η) →
        (game δ' ε η').toEnv.WeakIC d (fight δ' ε η')) := by sorry

end ReputationExit
