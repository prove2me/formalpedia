-- Prove2me | Theorems.hex_59.hex_fc.Thm_LindbladStructLearn_Mach_M11_admissible_prog11
-- name    : LindbladStructLearn.Mach.M11.admissible_prog11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:56:33.04498+00:00
-- url     : https://prove2.me/theorems/59fc16fc-23a5-5a5b-ba39-1a8a3a76333a
-- title:
--   The learner program is admissible
-- statement:
--   For every $k$, the program `prog11 k` is admissible in the sense of the mission's machine model: every constant-loading instruction loads a rational number (in particular the constants $c_0$ and $C_1$ of the rooted-Ursell analysis are explicit rationals), and the program contains no `accept` or `reject` instruction.
--
--   Admissibility is the side condition of Theorem 1.1 that rules out hiding non-computable real numbers in the program text.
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
theorem admissible_prog11 (k : ℕ) : Admissible (prog11 k) := by sorry
end LindbladStructLearn.Mach.M11
