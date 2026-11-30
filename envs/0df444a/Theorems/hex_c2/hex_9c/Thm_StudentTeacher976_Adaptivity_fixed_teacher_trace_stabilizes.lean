-- Prove2me | Theorems.hex_c2.hex_9c.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_stabilizes
-- name    : StudentTeacher976.Adaptivity.fixed_teacher_trace_stabilizes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:06:45.315137+00:00
-- url     : https://prove2.me/theorems/c29c40e0-ca40-523a-9e4d-56054c455b6a
-- title:
--   The fixed teacher stops before the budget and its trace stays constant
-- statement:
--   Let $W$ be a witness presentation, $f$ a tuple student of the prescribed shape on $k$ inputs of length $n$ with $q$ parallel queries, and $X$ any such input tuple. Assume the normalized student wins in $k$ rounds against every legal reply history. Run the fixed teacher of §3.1: it supplies the least uncovered positive coordinate with its least witness and copies the reply to every query.
--
--   There is a terminal round $t$ such that
--
--   $$
--   t<k,\qquad |\operatorname{Trace}(t)|=t,
--   $$
--
--   at which the teacher returns no refutation, and the actual causal trace is permanently constant:
--
--   $$
--   \forall s\ge t,\qquad \operatorname{Trace}(s)=\operatorname{Trace}(t).
--   $$
--
--   Thus the teacher first stops before the allotted budget; increasing the budget never appends a default reply or restarts the game. This result uses neither computational uniformity nor decision hardness, and the input words need not all be positive. It makes explicit the terminal-run behavior used in Claim3.1 and in Algorithm1's bounded simulation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p20 fixed-teacher setup and Claim3.1 proof (at most k-1 counterexamples in a winning k-round game); p21 Algorithm1 lines2–3 bounded simulation. Explicit terminal-state and permanent-trace form of the actual source execution.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.fixed_teacher_trace_stabilizes {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (X : List Word) (hX : TupleShape n k X)
    (hshape : TupleStudentShape W n k q f)
    (hwin : TupleStudentWins W n k q (normalize W f)) :
    ∃ t < k, (fixedTrace W f q X t).length = t ∧
      teacher W X (normalize W f X t
        ((fixedTrace W f q X t).map fun z => List.replicate q z)) = none ∧
      ∀ s : ℕ, t ≤ s → fixedTrace W f q X s = fixedTrace W f q X t := by sorry
