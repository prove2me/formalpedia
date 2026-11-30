-- Prove2me | Theorems.hex_aa.hex_7e.Thm_AMPLowDeg_RankOne_fcum_map
-- name    : AMPLowDeg.RankOne.fcum_map
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:09.487272+00:00
-- url     : https://prove2.me/theorems/aa7e768b-97be-5819-9017-5a59b4cc61ce
-- title:
--   Formal cumulants are invariant under relabelling
-- statement:
--   For an injective map $e:\iota\hookrightarrow\kappa$, a functional $m$ on finite subsets of $\kappa$ and a finite set $S\subseteq\iota$,
--
--   $$\mathrm{fcum}(m,e(S))=\mathrm{fcum}(m\circ e,S),$$
--
--   where $(m\circ e)(A)=m(e(A))$. Cumulants depend only on the family of variables, not on how it is labelled.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, eq. (2.3), p. 6

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem fcum_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ)
    (m : Finset κ → ℝ) (S : Finset ι) :
    fcum m (S.map e) = fcum (fun A => m (A.map e)) S := by sorry

end AMPLowDeg.RankOne
