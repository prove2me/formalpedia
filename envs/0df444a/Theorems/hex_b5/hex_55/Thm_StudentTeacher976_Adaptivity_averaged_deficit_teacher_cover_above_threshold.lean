-- Prove2me | Theorems.hex_b5.hex_55.Thm_StudentTeacher976_Adaptivity_averaged_deficit_teacher_cover_above_threshold
-- name    : StudentTeacher976.Adaptivity.averaged_deficit_teacher_cover_above_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:41:31.188118+00:00
-- url     : https://prove2.me/theorems/b555217f-8b54-591c-994d-bf5fc625909a
-- title:
--   A teacher advice cover from averaged deficits above a threshold
-- statement:
--   Let $U$ be a finite set of positive $n$-bit words, and let $f$ have the published tuple shape at positive width $k$ and positive query count $q$. Choose integers $1\le d\le k$ and a residual threshold $b\ge k-1$. For every $k$-element set $T$, let $\ell(T)$ be the length of its actual fixed-teacher trace.
--
--   Assume that each $V\subseteq U$ larger than $b$ has average trace deficit at least $d$:
--
--   $$\binom{|V|}k d\le\sum_{\substack{T\subseteq V\\|T|=k}}(k-\ell(T))\qquad(|V|>b).$$
--
--   Then there are reference sets $S_1,\ldots,S_t\subseteq U$, each of size $k-1$, and a residual set $R\subseteq U$ such that
--
--   $$t\le\left(\left\lfloor\frac{k-d}{d}\right\rfloor+1\right)(n+1),\qquad |R|\le b,$$
--
--   and every $x\in U$ either lies in $R$ or forms a good pair with some $S_j$.
--
--   This is the thresholded averaged form of the source's greedy advice cover. When $b>k-1$, it permits individual shortfall-free tuple runs, since the averaging condition is required only on sets larger than the residual threshold. At $b=k-1$, the source's uniform deficit hypothesis supplies the needed averages.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21, induced positive sets U_j, averaging of good pairs, affine shrinkage and residual advice set. Generalization using average actual trace deficits on induced sets above a chosen residual threshold b, with the source recovered at b=k-1 and unit deficit.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.averaged_deficit_teacher_cover_above_threshold {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d b : ℕ) (hk : 0<k) (hq : 0<q) (hd : 0<d) (hdk : d≤k) (hb : k-1≤b)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n)
    (haverage : ∀ V ⊆ U, b < V.card →
      V.card.choose k*d ≤ ∑ T ∈ V.powersetCard k, (k-(fixedTrace W f q (T.sort (·≤·)) k).length)) :
    ∃A : List (Finset Word),∃R : Finset Word,
      A.length≤((k-d)/d+1)*(n+1) ∧
      (∀S∈A,S⊆U ∧ S.card=k-1) ∧ R⊆U ∧ R.card≤b ∧
      ∀x∈U,x∈R ∨ ∃S∈A,GoodPair W n k q f S x := by sorry
