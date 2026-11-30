-- Prove2me | Theorems.hex_b0.hex_bd.Thm_StudentTeacher976_Adaptivity_quantitative_teacher_advice_cover
-- name    : StudentTeacher976.Adaptivity.quantitative_teacher_advice_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:25:22.062255+00:00
-- url     : https://prove2.me/theorems/b0bd4cda-bcf5-5bd0-b802-754e82384257
-- title:
--   Quantitative actual-teacher advice cover from uniform trace deficits
-- statement:
--   Let $W$ be a witness presentation, and let $f$ have the prescribed $(n,k,q)$ tuple-student shape with $k,q\ge1$. Let $U$ be any finite set of positive $n$-bit inputs. Fix an integer $d$ with $1\le d\le k$, and assume that every $k$-subset $V$ of $U$ has actual fixed-teacher trace $T_V$ satisfying
--
--   $$
--   |T_V|+d\le k.
--   $$
--
--   There are a list $A$ of reference sets and a residual set $R$ such that
--
--   $$
--   \begin{gathered}
--   |A|\le\left(\left\lfloor\frac{k-d}{d}\right\rfloor+1\right)(n+1),\qquad |R|<k,\\
--   S\subseteq U,\quad |S|=k-1\quad(S\in A),\qquad R\subseteq U,\\
--   \forall x\in U,\quad x\in R\ \lor\ \exists S\in A:\ (S,x)\text{ is good}.
--   \end{gathered}
--   $$
--
--   Goodness and the trace refer to the source's actual fixed teacher and normalized tuple game. No uniformity, winning, or hardness assumption is used in place of the explicit trace-deficit premise.
--
--   This is a quantitative refinement of the advice cover in Section3.1. The case $d=1$ gives the source budget $k(n+1)$. Larger uniform trace deficits reduce the reference-list bound. The theorem asserts existence of the advice sets, not an efficient procedure for choosing them.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp.20–21, construction of the reference sets S_j and final residual used in the decision advice. Derived quantitative refinement: actual trace deficit d supplies d good vertices per tuple and yields the explicit shorter cover budget; d=1 recovers the source bound.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped Classical

theorem StudentTeacher976.Adaptivity.quantitative_teacher_advice_cover {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d : ℕ) (hk : 0<k) (hq : 0<q) (hd : 0<d) (hdk : d≤k)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n)
    (hfast : ∀V⊆U,V.card=k → (fixedTrace W f q (V.sort (·≤·)) k).length+d≤k) :
    ∃A : List (Finset Word),∃R : Finset Word,
      A.length≤((k-d)/d+1)*(n+1) ∧
      (∀S∈A,S⊆U ∧ S.card=k-1) ∧ R⊆U ∧ R.card<k ∧
      ∀x∈U,x∈R ∨ ∃S∈A,GoodPair W n k q f S x := by sorry
