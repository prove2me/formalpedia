-- Prove2me | Theorems.hex_be.hex_20.Thm_QMatVecLB_CO2_amp_bound
-- name    : QMatVecLB.CO2.amp_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:51.1774+00:00
-- url     : https://prove2.me/theorems/be202c38-2cc6-41cf-af7d-e7d5dcab3dd5
-- title:
--   Median amplification of a 2/3-correct estimator
-- statement:
--   Let $Z$ be a finite outcome set with a probability law $p$ ($p\ge 0$, $\sum_z p(z)=1$). Let $\mathrm{val}:Z\to\mathbb R$ be decoded values, and let $\mathrm{succ}\subseteq Z$ be a set of *successful* outcomes with $p(\mathrm{succ})\ge 2/3$ such that every successful outcome satisfies $|\mathrm{val}(z)-V_0|\le\delta$.
--
--   Draw $r$ independent outcomes $z_1,\dots,z_r\sim p$, form the median $m$ of $\mathrm{val}(z_1),\dots,\mathrm{val}(z_r)$, and output $\Psi(m)$, where $\Psi(V)=e^{-1/(2V)}$ for $V>0$ and $\Psi(V)=0$ otherwise. Then
--   $$\Big|\,\mathbb E\,\Psi(m)-\Psi(V_0)\Big|\le 2\delta+\Big(\tfrac{19}{20}\Big)^{r}.$$
--
--   This is the boosting step (median trick) that turns a bounded-error algorithm into one whose expected decision is close to the ideal one.
-- source:
--   Childs, Quantum lower bounds for convex optimization and real matrix-vector query problems (STOC 2027 submission 252), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/252.pdf, Theorem 6.6 (boosting by repetition and median)

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core

open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false

namespace QMatVecLB.CO2

theorem amp_bound {Z : Type} [Fintype Z] (r : ℕ) (p val : Z → ℝ) (succ : Z → Prop)
    [DecidablePred succ] (V₀ δ : ℝ) (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (hsucc : (2 / 3 : ℝ) ≤ ∑ z, if succ z then p z else 0)
    (hval : ∀ z, succ z → |val z - V₀| ≤ δ) :
    |ampStat r p val - decPsi V₀| ≤ 2 * δ + (19 / 20 : ℝ) ^ r := by sorry

end QMatVecLB.CO2
