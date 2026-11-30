-- Prove2me | Theorems.hex_a6.hex_25.Thm_FeinbergLiang_ACOE_KConvex_of_min_attained
-- name    : FeinbergLiang.ACOE.KConvex_of_min_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:52.471703+00:00
-- url     : https://prove2.me/theorems/a625b289-8c5b-5842-8022-8cd10304eef9
-- title:
--   K-convexity is preserved by the ordering minimization
-- statement:
--   Let $K\ge0$ and let $G:\mathbb R\to\mathbb R$ be $K$-convex. Let $f:\mathbb R\to\mathbb R$ satisfy, for all $x\le y$, $f(x)\le G(x)$ and $f(x)\le K+G(y)$, and for every $x$ either $f(x)=G(x)$ or $f(x)=K+G(y)$ for some $y\ge x$. (That is, $f(x)=\min\{G(x),K+\min_{y\ge x}G(y)\}$ with the minimum attained.) Then $f$ is $K$-convex.
--
--   This is Scarf's preservation lemma; here no coercivity of $G$ at $-\infty$ is assumed, which is needed for discount factors below $1$ in the value iteration of Feinberg–Liang 2017a.
-- source:
--   Scarf 1960; Feinberg–Liang 2017a (arXiv:1609.03984) §4; used in Feinberg–Liang 2022, Lemma 4.7 proof (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem KConvex_of_min_attained (K : ℝ) (hK : 0 ≤ K) (G f : ℝ → ℝ) (hG : KConvex K G)
    (hle : ∀ x, f x ≤ G x) (hleK : ∀ x y, x ≤ y → f x ≤ K + G y)
    (hatt : ∀ x, f x = G x ∨ ∃ y, x ≤ y ∧ f x = K + G y) : KConvex K f := by sorry

end FeinbergLiang.ACOE
