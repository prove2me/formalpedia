-- Prove2me | Theorems.hex_94.hex_26.Thm_StudentTeacher976_Adaptivity_fixed_teacher_choice_specification
-- name    : StudentTeacher976.Adaptivity.fixed_teacher_choice_specification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:17:41.344193+00:00
-- url     : https://prove2.me/theorems/942687f0-75af-5101-8cbc-b4c07e43ae04
-- title:
--   Complete minimum-uncovered choice specification of the fixed teacher
-- statement:
--   Let $W$ be an exact-length witness presentation, $X$ an input tuple and $B$ a simultaneous batch of candidate tuples. Call a coordinate positive when it has a valid witness, and covered when some row of $B$ supplies a valid witness there. The source fixed teacher satisfies
--
--   $$\operatorname{Teacher}_W(X,B)=\operatorname{none}\quad\Longleftrightarrow\quad\text{every positive coordinate is covered}.$$
--
--   A nonterminal reply is exactly a pair consisting of the minimum positive uncovered index $j$ and a full tuple whose $j$th coordinate is the lexicographically least valid witness for $X_j$, with correctly sized zero fillers at all other coordinates. Equivalently, $j$ is positive and uncovered and every earlier positive coordinate is covered. The theorem gives both directions of this complete characterization, including the exact optional reply value. No shape, uniformity, winning or hardness premise is needed; it describes the published teacher on arbitrary tuple data.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 fixed-teacher paragraph: minimum positive index not witnessed by any query, lexicographically least true witness, and terminal case when no such index remains. Exact full-reply specification of the published teacher definition, including its fixed zero fillers.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.fixed_teacher_choice_specification {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (B : List (List Word)) :
    (teacher W X B=none ↔ ∀ j<X.length,
      (∃ w,ValidWitness W (X.getD j []) w) →
        ∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j [])) ∧
    ∀ z : TupleReply, teacher W X B=some z ↔
      ∃ (j : ℕ) (w : Word), j<X.length ∧
        (∃ v,ValidWitness W (X.getD j []) v) ∧
        (¬ ∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j [])) ∧
        (∀ h<j,(∃ v,ValidWitness W (X.getD h []) v) →
          ∃ Y∈B,ValidWitness W (X.getD h []) (Y.getD h [])) ∧
        leastWitness W (X.getD j [])=some w ∧
        z=(j,(List.range X.length).map fun h =>
          if h=j then w else List.replicate (W.length.eval (X.getD h []).length) false) := by sorry
