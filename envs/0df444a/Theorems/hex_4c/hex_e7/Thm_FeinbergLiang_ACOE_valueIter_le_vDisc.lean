-- Prove2me | Theorems.hex_4c.hex_e7.Thm_FeinbergLiang_ACOE_valueIter_le_vDisc
-- name    : FeinbergLiang.ACOE.valueIter_le_vDisc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:45.807932+00:00
-- url     : https://prove2.me/theorems/4ce785ae-81d9-58c6-8161-8a603030ea32
-- title:
--   Value iteration lower bound for discounted costs
-- statement:
--   Let $M$ be an MDP with nonnegative measurable cost $c$ (the $[0,\infty]$-valued part of the cost) and transition kernel $q$, and let $\alpha\ge 0$. Let $W_0=0,W_1,W_2,\dots$ be measurable functions $X\to[0,\infty]$ such that for every $N$, every state $x$ and every action $a$,
--
--   $$W_{N+1}(x)\le c(x,a)+\alpha\int_X W_N(y)\,q(dy\mid x,a).$$
--
--   Then for every (history-dependent, randomized) policy $\pi$, every $N$ and every initial state $x$,
--
--   $$W_N(x)\le \mathbb E^\pi_x\sum_{t=0}^{N-1}\alpha^t c(x_t,a_t)\le \mathbb E^\pi_x\sum_{t=0}^{\infty}\alpha^t c(x_t,a_t).$$
--
--   This is the standard lower bound of the $N$-horizon cost by $N$ steps of value iteration started from zero; it identifies the optimal discounted value as soon as a policy attaining the limit of value iteration is exhibited.
--
--   **Formalization Note** The trajectory law is Mathlib's Ionescu Tulcea measure `Kernel.trajMeasure`, as in the mission definitions.
-- source:
--   Standard (e.g. Bertsekas–Shreve 1978, Prop. 9.14); used for Feinberg–Liang 2022, (4.2) (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem valueIter_le_vDisc {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (M : MDP X A)
    (hc : Measurable (Function.uncurry M.cost)) (α : ℝ) (hα : 0 ≤ α) (W : ℕ → X → ℝ≥0∞)
    (hWm : ∀ N, Measurable (W N)) (hW0 : ∀ x, W 0 x = 0)
    (hW : ∀ N x a, W (N + 1) x ≤ M.cost x a + ENNReal.ofReal α * ∫⁻ y, W N y ∂(M.q (x, a)))
    (π : Policy X A) (N : ℕ) (x : X) :
    W N x ≤ vN M π N α x ∧ W N x ≤ vDisc M π α x := by sorry

end FeinbergLiang.ACOE
