-- Prove2me | Theorems.hex_cd.hex_f2.Thm_NSWUGHard_AQ_eta_facts
-- name    : NSWUGHard.AQ.eta_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:16:47.529477+00:00
-- url     : https://prove2.me/theorems/cdf2af92-15cb-5154-8ea5-777c9a7819e0
-- title:
--   Properties of $\eta_q$ (general Claim 3.1)
-- statement:
--   Let $q+1$ be prime and let $\eta_q$ be the uniform distribution on the $(q+1)^2$ tuples $(a,b,a+b,a+2b,\dots,a+qb)\in\{0,\dots,q\}^{q+2}$, arithmetic modulo $q+1$. Then
--
--   1. $\eta_q\ge0$;
--   2. $\eta_q$ is pairwise uniform: for distinct coordinates $j_1\neq j_2$ and all $s,t$, $\Pr_{w\sim\eta_q}[w_{j_1}=s,\ w_{j_2}=t]=\frac1{(q+1)^2}$; in particular $\eta_q$ is balanced and pairwise independent;
--   3. every tuple in the support of $\eta_q$ has a coordinate equal to $0$.
--
--   This is the analogue of Claim 3.1 for the general dictator test of Appendix A (the paper notes that $\eta_q$ satisfies the same properties as $\eta$).
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Appendix A, p. 26 (definition of $\eta_q$ and the remark that it satisfies Claim 3.1)

import Mathlib
import Definitions.hex_10.hex_5b.Def_NSWUGHard_Family3

noncomputable section
open Classical

namespace NSWUGHard.AQ

/-- Properties of `η_q` for `q + 1` prime: nonnegative, pairwise uniform (hence balanced and
pairwise independent), and every tuple in its support has a zero coordinate. -/
theorem eta_facts (q : ℕ) (hprime : (q + 1).Prime) :
    (∀ w, 0 ≤ etaQ q w) ∧
    (∀ j₁ j₂ : Fin (q + 2), j₁ ≠ j₂ → ∀ s t : Fin (q + 1),
      ∑ w ∈ Finset.univ.filter (fun w : Fin (q + 2) → Fin (q + 1) => w j₁ = s ∧ w j₂ = t),
        etaQ q w = 1 / ((q : ℝ) + 1) ^ 2) ∧
    (∀ w, etaQ q w ≠ 0 → ∃ j, w j = 0) := by sorry

end NSWUGHard.AQ
