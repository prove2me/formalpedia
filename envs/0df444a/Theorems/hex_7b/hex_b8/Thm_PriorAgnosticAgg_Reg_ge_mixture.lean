-- Prove2me | Theorems.hex_7b.hex_b8.Thm_PriorAgnosticAgg_Reg_ge_mixture
-- name    : PriorAgnosticAgg.Reg_ge_mixture
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:23:56.653928+00:00
-- url     : https://prove2.me/theorems/7bb8279b-0ba7-5d40-9258-6beb3d186126
-- title:
--   Yao's principle: worst-case regret dominates any two-point adversary average
-- statement:
--   This is the step "by Yao's principle" in the proofs of Theorems 3.4 and 5.1.
--
--   Let $f$ be an aggregation function and $\Pi$ a class of information structures, with worst-case regret $\mathrm{Reg}_\Pi[f]=\sup_{\Theta,\pi\in\Pi}L(f\mid\Theta,\pi)$. Suppose an adversary draws one of two admissible instances, $(\Theta_A,\pi_A)$ with probability $q\in[0,1]$ and $(\Theta_B,\pi_B)$ with probability $1-q$. Then
--   $$\mathrm{Reg}_\Pi[f]\ \ge\ q\,L(f\mid\Theta_A,\pi_A)+(1-q)\,L(f\mid\Theta_B,\pi_B).$$
--
--   Both lower bounds of the paper apply this with $q=\tfrac12$ to a pair of conditionally independent structures with different state spaces (Table 3 for Theorem 3.4, Table 5 for Theorem 5.1). They then minimize the right-hand side over $f$, which is a finite computation.
--
--   **Formalization Note** `Reg f P` is the supremum in `EReal` over all instances satisfying the class predicate `P`, so the real average is coerced to `EReal`.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 3.4 (display 'By Yao's principle', p. 14) and proof of Theorem 5.1 (p. 21)

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u

namespace PriorAgnosticAgg
theorem Reg_ge_mixture (f : ℝ → ℝ → ℝ) (P : Instance.{u} → Prop) (A B : Instance.{u})
    (hA : P A) (hB : P B) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((q * regret f A + (1 - q) * regret f B : ℝ) : EReal) ≤ Reg f P := by sorry
end PriorAgnosticAgg
