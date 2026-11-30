-- Prove2me | Theorems.hex_bc.hex_de.Thm_LindbladStructLearn_Mach_M11_prog11_placed
-- name    : LindbladStructLearn.Mach.M11.prog11_placed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:58:32.555181+00:00
-- url     : https://prove2.me/theorems/bcde305b-cf30-441c-95d7-153c0ae28eaa
-- title:
--   Placement of the update and initialization blocks in the learner program
-- statement:
--   For every $k$, the program `prog11 k` contains the compiled update block `UPD11 k` at address $a_U$, followed by the loop test (jump to $a_F$ when the round counter reaches $T$) and the jump back to the round entry $a_R$; the halting instruction (output from register $12$) at $a_F$; and the compiled initialization block `INIT11 k` at address $a_I$ followed by a jump to $a_R$. Both blocks are well formed.
--
--   This structural fact lets the correctness proofs of the rounds reason about the blocks in isolation.
--
--   **Formalization Note** This lemma is one step of the machine-level proof of Theorem 1.1 for the program `prog11 k`, which implements Algorithm 4 with the rooted-Ursell error map `FKhat`. The machine model (`MState`, `Exec2`, `Runs`, `DetRun`, `Reach`, `mass`, `wexp`), the program and its memory layout (record addresses `recA`, scratch cells `scC`, mask buffer `mbC`, backup cells `bkC`) and the specification functions are defined in `Definitions.Def_LindbladStructLearn_Learner11` and the definition files it imports. Throughout, a record index $j<K=K_c(k,n)$ enumerates digit vectors $D_j$ (`Dseq`) that encode Pauli pairs $Q_j=$ `pairOf` $D_j$ of support size at most $k$; `isIdxD` singles out the records that encode an index pair ($Q_{j,1}\neq I$).
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Theorem 1.1 and Algorithm 4 (Section 5), implemented on the mission's log-cost RAM model; corrected via the rooted Ursell transform (see the mission discussion)

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
theorem prog11_placed (k : ℕ) : Prog11Placed (prog11 k) k := by sorry
end LindbladStructLearn.Mach.M11
