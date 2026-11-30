-- Prove2me | Theorems.hex_6a.hex_65.Thm_StudentTeacher976_Adaptivity_least_witness_lexicographic_specification
-- name    : StudentTeacher976.Adaptivity.least_witness_lexicographic_specification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:14:27.759153+00:00
-- url     : https://prove2.me/theorems/6a6533dd-c35b-55dc-9ce0-295cdd5bcb87
-- title:
--   Complete lexicographic specification of the optional least witness
-- statement:
--   Let $W$ be an exact-length witness presentation and $x$ an input word. The source's optional lexicographic choice has the complete specification
--
--   $$\operatorname{leastWitness}_W(x)=\operatorname{none}\quad\Longleftrightarrow\quad\nexists w\;\operatorname{ValidWitness}_W(x,w),$$
--
--   and, for every word $w$,
--
--   $$\operatorname{leastWitness}_W(x)=\operatorname{some}(w)\quad\Longleftrightarrow\quad\operatorname{ValidWitness}_W(x,w)\ \land\ \forall v\;(\operatorname{ValidWitness}_W(x,v)\Rightarrow w\le_{\mathrm{lex}}v).$$
--
--   Lexicographic order places false before true. Validity includes the presentation's exact polynomial witness length. The equivalences include zero witness length and distinguish a successful empty witness from absence of a witness. They identify the teacher's ordered choice independently of its computational implementation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 fixed teacher supplies the least lexicographically true witness. Exact optional-choice specification for the published wordsOfLength/leastWitness definitions.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.least_witness_lexicographic_specification {i : ℕ} {L : Language} (W : WitnessPresentation i L) (x : Word) :
    (leastWitness W x=none ↔ ¬ ∃ w,ValidWitness W x w) ∧
    ∀ w : Word, leastWitness W x=some w ↔
      ValidWitness W x w ∧ ∀ v : Word,ValidWitness W x v → w≤v := by sorry
