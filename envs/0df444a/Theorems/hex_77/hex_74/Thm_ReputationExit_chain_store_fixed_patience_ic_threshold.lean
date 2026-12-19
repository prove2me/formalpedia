-- Prove2me | Theorems.hex_77.hex_74.Thm_ReputationExit_chain_store_fixed_patience_ic_threshold
-- name    : ReputationExit.chain_store_fixed_patience_ic_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:32:22.099677+00:00
-- url     : https://prove2.me/theorems/7774e7db-3129-54ea-9f91-e6b5c1b6861a
-- title:
--   Chain store at a fixed discount factor: Fight is incentive compatible iff $\varepsilon<\bar\varepsilon(d)=\frac1d\big(1-\frac{2}{d\,PF(d)}\big)$
-- statement:
--   The chain-store threshold $\bar\varepsilon$ of Section 4 has an exact analogue at every fixed discount factor. Incentive compatibility of the Fight posture reduces to a single upper bound on the post-entry survival probability $\varepsilon$ (Luo, *Reputation in the Shadow of Exit*, Section 4, p. 18, and the IC computation, pp. 34–35, at a fixed discount factor as in Appendix B.3, p. 42).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. The incumbent discounts at $d\in(0,1]$. Write
--   $$
--   PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)}
--   $$
--   for the value of fighting forever while entrants stay out, and assume $\frac{2\varepsilon}{1-d\varepsilon}\le PF(d)$, so that Fight is a Stackelberg action. Define
--   $$
--   \bar\varepsilon(d)=\frac1d\Big(1-\frac{2}{d\,PF(d)}\Big).
--   $$
--
--   **Statement.**
--
--   1. Fight satisfies strict $c^*$ incentive compatibility at $d$ if and only if $\varepsilon<\bar\varepsilon(d)$.
--   2. Fight satisfies weak $c^*$ incentive compatibility at $d$ if and only if $\varepsilon\le\bar\varepsilon(d)$.
--
--   At $d=1$, $PF(1)=K$ and $\bar\varepsilon(1)=1-\frac2K=\bar\varepsilon$, which recovers the undiscounted threshold of Section 4. Of the two incentive constraints, only the one against entry binds. The constraint against staying out reduces to $\varepsilon<\frac1d\big(1-\frac{2-\eta}{PF(d)}\big)$, which is implied because $\frac2d>2-\eta$.
--
--   **Formalization Note.** `StrictIC d (fight δ ε η)` and `WeakIC d (fight δ ε η)` are Definition 2 at discount factor $d$, with $V_*$ given by `lowerStackelberg d`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 4, p. 18 (threshold epsilon-bar, Tables 1-2) and the IC computation, pp. 34-35; Definition 2, p. 10; Appendix B.3, p. 42

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, the threshold ε̄ of Section 4 (p. 18; IC computation pp. 34-35) at a fixed discount factor (Appendix B.3, p. 42): in the chain-store game with d ∈ (0,1] and 2ε/(1-dε) ≤ PF(d), Fight is strictly incentive compatible iff ε < ε̄(d) := (1 - 2/(d PF(d)))/d, and weakly incentive compatible iff ε ≤ ε̄(d). At d = 1, ε̄(1) = 1 - 2/K is the paper's threshold. -/
theorem chain_store_fixed_patience_ic_threshold (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hstack : 2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η))) :
    ((game δ ε η).toEnv.StrictIC d (fight δ ε η) ↔
      ε < (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d) ∧
    ((game δ ε η).toEnv.WeakIC d (fight δ ε η) ↔
      ε ≤ (1 - 2 / (d * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))) / d) := by sorry

end ReputationExit
