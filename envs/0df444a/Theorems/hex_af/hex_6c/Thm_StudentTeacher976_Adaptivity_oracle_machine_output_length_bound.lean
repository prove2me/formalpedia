-- Prove2me | Theorems.hex_af.hex_6c.Thm_StudentTeacher976_Adaptivity_oracle_machine_output_length_bound
-- name    : StudentTeacher976.Adaptivity.oracle_machine_output_length_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:48:06.479114+00:00
-- url     : https://prove2.me/theorems/af6c27fc-e759-5b32-b9d3-5b8c03d75bf7
-- title:
--   Actual oracle-machine output length at every elapsed time
-- statement:
--   Let $M$ be a finite transition-table oracle machine, $O$ any Boolean-valued oracle, $x$ any binary input string, and $t\in\mathbb N$ any elapsed time. For its actual work-tape output reader,
--
--   $$|M^O(x,t)|\le |x|+t+1.$$
--
--   This bound holds whether or not the machine has halted. Each ordinary transition moves the work head by at most one cell; querying the oracle does not write an unbounded string on the work tape. The lemma supplies the quantitative output-size estimate used when polynomial-clock student computations are given polynomial candidate bounds.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 and Section3.1 p20, polynomially bounded outputs of uniform oracle students. Operational quantitative supporting lemma for the published QAdvFew.PoQOracle.OTM finite transition-table implementation.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.oracle_machine_output_length_bound (M : OTM) (O : Oracle) (x : List Bool) (t : ℕ) :
    (M.output O x t).length ≤ x.length + t + 1 := by sorry
