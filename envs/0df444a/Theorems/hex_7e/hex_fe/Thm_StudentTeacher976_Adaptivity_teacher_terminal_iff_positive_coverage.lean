-- Prove2me | Theorems.hex_7e.hex_fe.Thm_StudentTeacher976_Adaptivity_teacher_terminal_iff_positive_coverage
-- name    : StudentTeacher976.Adaptivity.teacher_terminal_iff_positive_coverage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:33:25.538263+00:00
-- url     : https://prove2.me/theorems/7efee9ee-a139-47fc-b567-4135da3f03a5
-- title:
--   The fixed teacher stops exactly when all positive coordinates are covered
-- statement:
--   Let $W$ present a language by exact-length valid witnesses. Let $X$ be any finite input list and $B$ any finite list of candidate tuples. Use the fixed teacher of §3.1: it searches for the first positive coordinate that no candidate witnesses and returns that coordinate with its least witness.
--
--   The teacher is terminal exactly when the batch covers every positive coordinate:
--
--   $$
--   \operatorname{Teacher}_{W}(X,B)=\mathrm{none}
--   \quad\Longleftrightarrow\quad
--   \forall j<|X|,\quad
--   \bigl(\exists w\;\operatorname{Valid}_{W}(X_j,w)\bigr)
--   \Longrightarrow
--   \exists Y\in B\;\operatorname{Valid}_{W}(X_j,Y_j).
--   $$
--
--   The covering candidate may depend on the coordinate; the source's normalization step combines the available witnesses. No common input length, candidate shape, query count, winning condition, computational restriction or hardness assumption is needed for this characterization. Empty lists and witness length zero are included.
--
--   This is the stopping condition immediately preceding Claim3.1 on p.20. It supplies the positive target witness used when Algorithm1's simulation reaches a terminal state on p.21.
--
--   **Formalization Note** Coordinate projections read a missing candidate entry as the empty word, as specified by the published teacher definition.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p20 fixed-teacher paragraph immediately before Claim3.1 (minimum uncovered positive coordinate and the case with no such minimum); p21 Algorithm1 lines2–3. Exact finite-search characterization of the published fixed teacher, including least-witness search correctness.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.teacher_terminal_iff_positive_coverage {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (batch : List (List Word)) :
    teacher W X batch = none ↔
      ∀ j : ℕ, j < X.length → (∃ w, ValidWitness W (X.getD j []) w) →
        ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []) := by sorry
