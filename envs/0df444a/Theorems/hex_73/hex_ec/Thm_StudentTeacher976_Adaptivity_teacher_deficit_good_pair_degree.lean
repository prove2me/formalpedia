-- Prove2me | Theorems.hex_73.hex_ec.Thm_StudentTeacher976_Adaptivity_teacher_deficit_good_pair_degree
-- name    : StudentTeacher976.Adaptivity.teacher_deficit_good_pair_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:12:45.197158+00:00
-- url     : https://prove2.me/theorems/73ecb084-7516-4d6e-afe5-a29137b9e086
-- title:
--   Actual teacher trace deficits amplify the good-pair covering degree
-- statement:
--   Let $W$ be a witness presentation and let $f$ have the prescribed $(n,k,q)$ tuple-student shape, with $k,q\ge1$. Let $U$ be any finite set of positive $n$-bit inputs with $k\le|U|$. Fix a nonnegative integer $d$.
--
--   For each $k$-subset $V$ of $U$, let $T_V$ be the actual fixed-teacher trace on its sorted tuple, up to the budget $k$. Suppose every such run leaves at least $d$ coordinates unnamed in the sense that
--
--   $$
--   |T_V|+d\le k.
--   $$
--
--   Then some $(k-1)$-subset $S$ of $U$ satisfies
--
--   $$
--   d\,(|U|-k+1)
--   \le k\,\bigl|\{x\in U\setminus S:(S,x)\text{ is good}\}\bigr|.
--   $$
--
--   Goodness refers to the published actual-run predicate. Neither uniform computation nor a winning-student assumption is required: the explicit trace-length premise is the only run-length condition. The case $d=1$ recovers the source degree bound when a normalized winning game supplies a strict short-trace bound. Larger deficits give proportionally greater guaranteed good-extension degree.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p.20, Claim3.1 and the following good-pair counting/averaging bound. Derived quantitative refinement using actual fixed-teacher trace deficits and the exact good-vertex count; the source unit-deficit bound is recovered at d=1.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped Classical

theorem StudentTeacher976.Adaptivity.teacher_deficit_good_pair_degree {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d : ℕ) (hk : 0<k) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n) (hku : k≤U.card)
    (hfast : ∀V⊆U,V.card=k →
      (fixedTrace W f q (V.sort (·≤·)) k).length+d≤k) :
    ∃S⊆U,S.card=k-1 ∧
      d*(U.card-k+1)≤k*(U.filter fun x=>x∉S ∧ GoodPair W n k q f S x).card := by sorry
