-- Prove2me | Theorems.hex_79.hex_d1.Thm_NSWUGHard_theorem_A_1
-- name    : NSWUGHard.theorem_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:42.243795+00:00
-- url     : https://prove2.me/theorems/79d12570-5837-5111-8d29-af6dd6cd81f1
-- title:
--   Theorem A.1 (General Dictator Test) — completeness (1 − ε)/(q+1)^{R−1} and soundness 1 − (q/(q+1))^{q+2} + ε
-- statement:
--   Let $q\ge1$ with $q+1$ prime and $\varepsilon\in(0,1)$. In Problem Instance Family 3, for every positive integer $R$ and every allocation $X$ in which $q(q+1)^{R-1}$ agents receive a large good, let $N'$ be the agents receiving none.
--
--   **Completeness.** If $f_X(x)=\mathbb 1\{x_i>0\}$ for some $i\in[R]$, there is an allocation $X'$ with $f_{X'}=f_X$ and $v_u(X'_u)\ge(1-\varepsilon)/(q+1)^{R-1}$ for every $u\in N'$.
--
--   **Soundness.** There are an integer $d\ge1$ and $\tau>0$, depending only on $q$ and $\varepsilon$ (not on $R$ or $X$), such that if $\mathrm{Inf}^{\le d}_i(f_X)\le\tau$ for all $i\in[R]$, then $\sum_{u\in N'}v_u(X_u)\le1-\big(\tfrac{q}{q+1}\big)^{q+2}+\varepsilon$.
--
--   Differences from the source:
--   - reading: "There exists a d > 0 and τ > 0 such that …" (after fixing the instance) → ∃ d ≥ 1 (an integer) and τ > 0 before ∀ R and ∀ X; reason: as in Theorem 3.4, d and τ come from Theorem 2.6 applied to η'_(q,ε) and ε; with d, τ allowed to depend on R the clause is vacuous
--   - reading: "For every tuple of q+2 agents" → every ordered (q+2)-tuple of not necessarily distinct agents, each agent of the tuple valuing the good once; reason: p_(q,ε) is a distribution over all (q+2)-tuples, as in Family 1 where the paper says "not necessarily distinct"
--   - generalization: ε as in Section 3 (a small rational constant in (0, 1)) → every real ε ∈ (0, 1); reason: rationality is never used; the appendix does not restate the range of ε
--   - encoding: f_X : [q]_0^R → {0, 1} → real-valued function with values 0 and 1; reason: influences are defined for real functions
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Theorem A.1, p. 26 (PDF 26)

import Mathlib
import Definitions.hex_10.hex_5b.Def_NSWUGHard_Family3
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence

noncomputable section
open Classical

namespace NSWUGHard

/-- **Theorem A.1 (General Dictator Test)** (arXiv:2605.27098v2, Appendix A, p. 26). Let `q ≥ 1`
with `q + 1` prime and `ε ∈ (0, 1)`. In Problem Instance Family 3, for every `R ≥ 1` and every
allocation `X` in which `q·(q+1)^{R−1}` agents receive a large good, with `N'` the agents who
receive none:
* Completeness: if `f_X(x) = 1{x_i > 0}` for some `i`, there is an allocation `X'` with
  `f_{X'} = f_X` and `v_u(X'_u) ≥ (1 − ε)/(q+1)^{R−1}` for every `u ∈ N'`.
* Soundness: there are `d ≥ 1` and `τ > 0` (depending only on `q` and `ε`) such that if
  `Inf_i^{≤d}(f_X) ≤ τ` for all `i ∈ [R]`, then `Σ_{u∈N'} v_u(X_u) ≤ 1 − (q/(q+1))^{q+2} + ε`. -/
theorem theorem_A_1 (q : ℕ) (hq : 1 ≤ q) (hprime : (q + 1).Prime) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (∀ R : ℕ, 0 < R → ∀ X : Allocation (AgentQ q R) (GoodQ q R),
        (largeRecipientsQ X).card = q * (q + 1) ^ (R - 1) →
        ∀ i : Fin R, (∀ x, fXQ X x = if 0 < x i then 1 else 0) →
        ∃ X' : Allocation (AgentQ q R) (GoodQ q R), fXQ X' = fXQ X ∧
          ∀ u, u ∉ largeRecipientsQ X →
            (1 - ε) / ((q : ℝ) + 1) ^ (R - 1) ≤ bundleValue (famQVal q R ε) X' u) ∧
    (∃ d : ℕ, 0 < d ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ R : ℕ, 0 < R → ∀ X : Allocation (AgentQ q R) (GoodQ q R),
        (largeRecipientsQ X).card = q * (q + 1) ^ (R - 1) →
        (∀ i : Fin R, degInfluence (q := q) (fXQ X) d i ≤ τ) →
        ∑ u ∈ Finset.univ.filter (fun u => u ∉ largeRecipientsQ X),
            bundleValue (famQVal q R ε) X u ≤ 1 - ((q : ℝ) / ((q : ℝ) + 1)) ^ (q + 2) + ε) := by sorry

end NSWUGHard
