-- Prove2me | Theorems.hex_b6.hex_a1.Thm_StudentTeacher976_Adaptivity_scaled_averaged_deficit_teacher_cover
-- name    : StudentTeacher976.Adaptivity.scaled_averaged_deficit_teacher_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:51:41.635486+00:00
-- url     : https://prove2.me/theorems/b6a16a72-e52b-53a0-9dd1-e35f64e4ef00
-- title:
--   A thresholded teacher cover from fractional average deficits
-- statement:
--   Let $U$ be a finite set of positive $n$-bit words, and let $f$ have the published student shape at positive tuple width $k$ and query count $q$. Let $s,d>0$ satisfy $d\le sk$, and let $b\ge k-1$ be a residual threshold. Write $\ell(T)$ for the actual fixed-teacher trace length on a $k$-element set $T$.
--
--   Assume that every $V\subseteq U$ larger than $b$ satisfies
--
--   $$\binom{|V|}k d\le s\sum_{\substack{T\subseteq V\\|T|=k}}(k-\ell(T)).$$
--
--   Then there are reference sets $S_j\subseteq U$ of size $k-1$ and a residual set $R\subseteq U$ such that
--
--   $$\#\{S_j\}\le\left(\left\lfloor\frac{sk-d}{d}\right\rfloor+1\right)(n+1),\qquad |R|\le b,$$
--
--   and every $x\in U$ is residual or forms a good pair with some $S_j$.
--
--   The scaled hypothesis is an average trace-deficit bound of $d/s$. The tuple width and actual teacher budget remain $k$; the parameter $sk$ appears in the cover recurrence. Unit scale recovers the integer-average threshold cover.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21, good-pair incidence averages and affine shrinking of induced positive sets. Generalized scaled average-deficit cover with residual threshold; clearing the mean denominator gives analysis coefficient sk while preserving actual tuple width k.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.scaled_averaged_deficit_teacher_cover {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d s b : ℕ) (hk : 0<k) (hq : 0<q) (hd : 0<d) (hdk : d ≤ s*k) (hscale : 0 < s) (hb : k-1≤b)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n)
    (haverage : ∀ V ⊆ U, b < V.card →
      V.card.choose k*d ≤ s * (∑ T ∈ V.powersetCard k, (k-(fixedTrace W f q (T.sort (·≤·)) k).length))) :
    ∃A : List (Finset Word),∃R : Finset Word,
      A.length≤((s*k-d)/d+1)*(n+1) ∧
      (∀S∈A,S⊆U ∧ S.card=k-1) ∧ R⊆U ∧ R.card≤b ∧
      ∀x∈U,x∈R ∨ ∃S∈A,GoodPair W n k q f S x := by sorry
