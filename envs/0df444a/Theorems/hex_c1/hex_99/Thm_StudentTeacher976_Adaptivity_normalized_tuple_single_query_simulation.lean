-- Prove2me | Theorems.hex_c1.hex_99.Thm_StudentTeacher976_Adaptivity_normalized_tuple_single_query_simulation
-- name    : StudentTeacher976.Adaptivity.normalized_tuple_single_query_simulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:49:19.228058+00:00
-- url     : https://prove2.me/theorems/c1992b89-f163-5833-b284-ac813f643cd5
-- title:
--   One-query simulation preserves the normalized tuple game and its fixed-teacher trace
-- statement:
--   Let $W$ be a bounded witness presentation. Fix an input-word length $n$, a tuple size and round budget $k$, and a positive simultaneous-query count $q$. Suppose $f$ has the prescribed tuple shape on every legal history and its normalization wins the $k$-round, $q$-query tuple game against every legal complete history.
--
--   Then there is a tuple student $g$ with one query per round such that
--
--   $$
--   \begin{gathered}
--   g\text{ has the required }(n,k,1)\text{ shape},\\
--   \operatorname{normalize}_W(g)\text{ wins the }(n,k,1)\text{ game},\\
--   \operatorname{Trace}_{W,g,1}(X,t)=\operatorname{Trace}_{W,f,q}(X,t)
--   \quad(\operatorname{TupleShape}_{n,k}(X),\ t\le k).
--   \end{gathered}
--   $$
--
--   The trace equality concerns the full lists of actual fixed-teacher replies, including the selected indices, least witnesses, and zero fillers. Winning remains quantified over every legal reply history, rather than only the fixed-teacher run.
--
--   This is a semantic reduction for the source's witness-tuple predicate at fixed sizes. It neither asserts that one transducer realizes these choices simultaneously at all sizes nor transfers a student for an unrelated faithful refutation predicate. The separate finite uniform-realization theorem can realize this fixed-size game when needed.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p.20, normalization to retain all received witnesses and the fixed teacher supplying a common reply to all simultaneous queries. Derived semantic one-query simulation of this operational witness-tuple game; not a claim about arbitrary presentations.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.normalized_tuple_single_query_simulation {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f)
    (hw : TupleStudentWins W n k q (normalize W f)) :
    ∃g : TupleStudent,TupleStudentShape W n k 1 g ∧
      TupleStudentWins W n k 1 (normalize W g) ∧
      ∀X,TupleShape n k X → ∀t,t≤k → fixedTrace W g 1 X t=fixedTrace W f q X t := by sorry
