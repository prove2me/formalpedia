-- Prove2me | Theorems.hex_cc.hex_76.Thm_StudentTeacher976_Adaptivity_average_teacher_deficit_good_pair_degree
-- name    : StudentTeacher976.Adaptivity.average_teacher_deficit_good_pair_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:37:17.471361+00:00
-- url     : https://prove2.me/theorems/cc76f066-1b93-5f7a-946a-04dc735fc2a8
-- title:
--   Good-pair degree from an average teacher deficit
-- statement:
--   Fix a witness presentation $W$, a tuple student $f$ with the published shape at length $n$, width $k>0$ and query count $q>0$, and a finite set $U$ of positive $n$-bit words with $N=|U|\ge k$. For a $k$-element subset $V\subseteq U$, let $\ell(V)$ be the length of its actual fixed-teacher trace and let
--
--   $$\delta(V)=k-\ell(V).$$
--
--   Let $d$ be a nonnegative integer. If the average trace deficit is at least $d$, equivalently
--
--   $$\binom Nk d\le\sum_{\substack{V\subseteq U\\|V|=k}}\delta(V),$$
--
--   then there is a reference set $S\subseteq U$ of size $k-1$ such that
--
--   $$d(N-k+1)\le k\,|\{x\in U\setminus S:(S,x)\text{ is good}\}|.$$
--
--   This is the averaged form of the good-pair degree estimate following Claim 3.1. It allows some tuple runs to have deficit smaller than $d$, provided their aggregate deficit meets the displayed bound. The original pointwise trace-deficit hypothesis implies this average condition.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20, Claim3.1 omitted-coordinate argument and subsequent good-pair incidence averaging. Generalized quantitative form using exact actual-run omitted-coordinate counts and an aggregate deficit assumption rather than a pointwise bound.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.average_teacher_deficit_good_pair_degree {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d : ℕ) (hk : 0<k) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n) (hku : k≤U.card)
    (haverage : U.card.choose k*d ≤
      ∑ V ∈ U.powersetCard k, (k-(fixedTrace W f q (V.sort (·≤·)) k).length)) :
    ∃S⊆U,S.card=k-1 ∧
      d*(U.card-k+1)≤k*(U.filter fun x=>x∉S ∧ GoodPair W n k q f S x).card := by sorry
