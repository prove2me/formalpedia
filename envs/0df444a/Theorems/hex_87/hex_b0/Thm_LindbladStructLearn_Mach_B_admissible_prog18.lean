-- Prove2me | Theorems.hex_87.hex_b0.Thm_LindbladStructLearn_Mach_B_admissible_prog18
-- name    : LindbladStructLearn.Mach.B.admissible_prog18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:34:12.62004+00:00
-- url     : https://prove2.me/theorems/87b0b001-7fb0-46ef-a620-dae8d659d0d4
-- title:
--   The 5.18 learner is an admissible program
-- statement:
--   The learner `prog18 k` is an admissible program of the machine for every $k$: every instruction it contains is admissible (in particular every experiment instruction has the allowed form).
--
--   **Formalization Note** This is an auxiliary lemma in the machine-level verification of the learner `prog18 k` of Supplement Theorem 5.18, defined in `Definitions.Def_LindbladStructLearn_Learner18` (which builds on `Learner13` and `Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`; `DetRun P m s u` means that program `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.18 and its proof (Section 5.5, Lemma 5.19, eqs. (5.190)–(5.199)), Algorithm 5 (p.46), Theorem 5.11: machine-level verification of the Gibbs-state learner

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem admissible_prog18 (k : ℕ) : Admissible (prog18 k) := by sorry
end LindbladStructLearn.Mach.B
