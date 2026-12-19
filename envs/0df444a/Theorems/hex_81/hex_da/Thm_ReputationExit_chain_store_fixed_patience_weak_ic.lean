-- Prove2me | Theorems.hex_81.hex_da.Thm_ReputationExit_chain_store_fixed_patience_weak_ic
-- name    : ReputationExit.chain_store_fixed_patience_weak_ic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:27:53.693948+00:00
-- url     : https://prove2.me/theorems/81da25d8-6d4b-50d9-b622-ede6811ff0c6
-- title:
--   Chain store at a fixed discount factor: weak incentive compatibility of Fight in closed form
-- statement:
--   This is an exact criterion for weak incentive compatibility of the Fight posture in the chain store at any fixed discount factor (Luo, *Reputation in the Shadow of Exit*, Definition 2, p. 10, at a fixed discount factor as in Appendix B.3, p. 42, computed for the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$ and $\eta>0$. The incumbent discounts at $d\in(0,1]$. Write
--   $$
--   V_0(d)=\frac{2\varepsilon}{1-d\varepsilon},\qquad PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)},\qquad D(d)=(2-\eta)+d\Big(1-\frac\eta2\Big)V_0(d),
--   $$
--   and assume $V_0(d)\le PF(d)$, so that $V_*(d)=PF(d)$.
--
--   **Statement.** Fight satisfies weak $c^*$ incentive compatibility at $d$, that is, for every $\beta\in[0,1]$ and every best reply $\alpha\in N(\beta\,\text{Fight})$,
--   $$
--   f(\alpha,0)\big[v(\alpha,0)+d\,\overline V_0(d)\big]\le f(\alpha,\text{Fight})\big[v(\alpha,\text{Fight})+d\,V_*(d)\big]
--   $$
--   (in the platform's additive form), if and only if
--   $$
--   V_0(d)\le d\varepsilon\,PF(d)\qquad\text{and}\qquad D(d)\le PF(d).
--   $$
--
--   The two inequalities are the incentive constraints against the two pure replies, entry and staying out. Because the constraint is affine in the entry probability, these are the only ones that matter. Together with the strict criterion, this separates the regimes of Theorem 1 (both strict), of its converse (one reversed), and the knife-edge cases.
--
--   **Formalization Note.** `WeakIC d (fight δ ε η)` is Definition 2 (weak version) at discount factor $d$, with $V_*$ given by `lowerStackelberg d`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Definition 2, p. 10; Appendix B.3, Definition B.1, p. 42; Section 4, p. 18 (chain-store game, Tables 1-2) and the IC computation, pp. 34-35

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Definition 2 (weak c* incentive compatibility, p. 10) at a fixed discount factor (Appendix B.3, Definition B.1, p. 42), computed for the chain-store game of Section 4 (Tables 1-2, p. 18; IC computation pp. 34-35): at d ∈ (0,1] with 2ε/(1-dε) ≤ PF(d), Fight is weakly incentive compatible iff 2ε/(1-dε) ≤ dε PF(d) and (2-η) + d(1-η/2)·2ε/(1-dε) ≤ PF(d). -/
theorem chain_store_fixed_patience_weak_ic (δ ε η : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hstack : 2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η))) :
    (game δ ε η).toEnv.WeakIC d (fight δ ε η) ↔
      (2 * ε / (1 - d * ε) ≤ d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η))) ∧
        (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) ≤
          (1 - η) * (2 - δ) / (1 - d * (1 - η))) := by sorry

end ReputationExit
