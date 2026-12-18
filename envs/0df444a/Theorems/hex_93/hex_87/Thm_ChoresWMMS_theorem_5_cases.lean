-- Prove2me | Theorems.hex_93.hex_87.Thm_ChoresWMMS_theorem_5_cases
-- name    : ChoresWMMS.theorem_5_cases
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:39:39.31771+00:00
-- url     : https://prove2.me/theorems/93876693-a93c-5192-ab4e-60431ee0f152
-- title:
--   Theorem 5, Cases 1 and 2: every allocation of the Table 7 instance has ratio at least $\alpha$
-- statement:
--   These are the two cases in the proof of Theorem 5 (Appendix C.2).
--
--   Let $n\ge2$, let $\alpha=\frac{n+\sqrt{5n^2-4n}}{2n}$, and let $I$ be the instance of Table 7, with agents $a_1,\dots,a_n$ and items $M_1\cup M_2\cup M_3$. Let $A$ be any allocation. Then:
--
--   1. **The ratio.** $\alpha$ satisfies
--   $$
--   1+\frac{n-1}{n\alpha}=\alpha .
--   $$
--   2. **Case 1.** If some item $e\in M_1\cup M_2$ is given to an agent $a_i$ with $i\ge2$, then $v_i(A_i)\ge\alpha\cdot\mathrm{WMMS}_i$.
--   3. **Case 2.** If every item of $M_1\cup M_2$ is given to $a_1$, then $v_1(A_1)\ge\alpha\cdot\mathrm{WMMS}_1$.
--
--   Every allocation falls into one of the two cases, so no allocation is better than $\alpha$-WMMS. That is Theorem 5.
--
--   **Formalization Note.** The instance is the published `ChoresWMMS.t5I n`, with $a_1$ the agent of index $0$. Items of $M_1\cup M_2$ are those of index below $n$. The paper's Case 2 bounds the ratio of $a_1$, which is the agent that receives $M_1\cup M_2$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.2, pp. 34-35, Case 1 and Case 2 (1 + (n-1)/(n alpha) = alpha)

import Definitions.hex_00.hex_25.Def_ChoresWMMS_Theorem5Instance

namespace ChoresWMMS

open Finset

theorem theorem_5_cases (n : ℕ) [NeZero n] (hn : 2 ≤ n) (A : Fin (n + (n - 1)) → Fin n) :
    1 + ((n : ℝ) - 1) / (n * t5α n) = t5α n ∧
    (∀ e : Fin (n + (n - 1)), e.val < n → (A e).val ≠ 0 →
      t5α n * WMMS (t5I n) (A e) ≤ (t5I n).cost (A e) (bundle A (A e))) ∧
    ((∀ e : Fin (n + (n - 1)), e.val < n → (A e).val = 0) →
      ∀ a : Fin n, a.val = 0 → t5α n * WMMS (t5I n) a ≤ (t5I n).cost a (bundle A a)) := by sorry

end ChoresWMMS
