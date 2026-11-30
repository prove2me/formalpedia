-- Prove2me | Theorems.hex_9d.hex_10.Thm_AMPLowDeg_RankOne_fcum_hasDerivAt
-- name    : AMPLowDeg.RankOne.fcum_hasDerivAt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:21:44.374441+00:00
-- url     : https://prove2.me/theorems/9d1032d9-b75c-5d5e-83de-53892a69e401
-- title:
--   Derivative of a formal cumulant under exponential tilting
-- statement:
--   Let $m_t$ be a family of functionals on the subsets of a finite set $S\neq\varnothing$, let $a\notin S$, and suppose that for every $A\subseteq S$ the map $t\mapsto m_t(A)$ is differentiable at $t_0$ with
--
--   $$\frac{d}{dt}m_t(A)\Big|_{t_0}=m_{t_0}(A\cup\{a\})-m_{t_0}(\{a\})\,m_{t_0}(A).$$
--
--   Then the formal cumulant is differentiable at $t_0$ and
--
--   $$\frac{d}{dt}\,\mathrm{fcum}(m_t,S)\Big|_{t_0}=\mathrm{fcum}(m_{t_0},S\cup\{a\}).$$
--
--   This is the computation (4.6)–(4.7) in the proof of Lemma 4.1: differentiating a cumulant in the field of one coordinate adjoins one more copy of that coordinate.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, proof of Lemma 4.1, eqs. (4.6)-(4.7), p. 12

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem fcum_hasDerivAt {ι : Type*} [DecidableEq ι] (m : ℝ → Finset ι → ℝ) (t₀ : ℝ)
    (a : ι) (S : Finset ι) (ha : a ∉ S) (hS : S.Nonempty)
    (hd : ∀ A ⊆ S, HasDerivAt (fun t => m t A) (m t₀ (insert a A) - m t₀ {a} * m t₀ A) t₀) :
    HasDerivAt (fun t => fcum (m t) S) (fcum (m t₀) (insert a S)) t₀ := by sorry

end AMPLowDeg.RankOne
