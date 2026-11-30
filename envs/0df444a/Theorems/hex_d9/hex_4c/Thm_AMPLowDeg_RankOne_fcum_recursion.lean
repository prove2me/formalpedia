-- Prove2me | Theorems.hex_d9.hex_4c.Thm_AMPLowDeg_RankOne_fcum_recursion
-- name    : AMPLowDeg.RankOne.fcum_recursion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:09.820426+00:00
-- url     : https://prove2.me/theorems/d94c0c8a-6c69-5a88-b333-1b6a668094ef
-- title:
--   Moment–cumulant recursion for formal cumulants
-- statement:
--   Let $m$ be a functional on the finite subsets of an index set with $m(\varnothing)=1$, and let $\kappa(T)=\mathrm{fcum}(m,T)$ be its formal cumulants (the partition formula (2.3)). For every finite set $S$ and every index $a\notin S$,
--
--   $$m(\{a\}\cup S)=\sum_{J\subseteq S}\kappa(\{a\}\cup J)\,m(S\setminus J).$$
--
--   This is the identity behind Lemma A.4: it expresses a moment through the cumulants of the blocks containing the distinguished index. It is a pure identity of finite sums over set partitions, valid for every functional $m$.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Lemma A.4 (p. 22) and its proof, eq. (A.1)

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem fcum_recursion {ι : Type*} [DecidableEq ι] (m : Finset ι → ℝ) (hm : m ∅ = 1)
    (a : ι) (S : Finset ι) (ha : a ∉ S) :
    m (insert a S) = ∑ J ∈ S.powerset, fcum m (insert a J) * m (S \ J) := by sorry

end AMPLowDeg.RankOne
