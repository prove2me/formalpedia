-- Prove2me | Theorems.hex_7e.hex_3d.Thm_LindbladStructLearn_Mach_B_rounds18
-- name    : LindbladStructLearn.Mach.B.rounds18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:17:58.534375+00:00
-- url     : https://prove2.me/theorems/7e3d991b-f52a-5537-8e23-0691da968e2d
-- title:
--   All rounds of Algorithm 5 on the machine
-- statement:
--   From the round invariant for round $0$ with $x=0$, the machine performs all $T\ge1$ rounds within $T\cdot\mathrm{Br18}$ steps and halts with decoded output equal to the $T$-th iterate $\mathrm{alg5Iter}(\hat F_g)^T(0)$ of Algorithm 5.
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
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
theorem rounds18 {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (Prm : RParams) (d m : ℕ) (β : ℝ) (yh : HIdx n k → ℂ)
    (D0 : List ℝ) (T : ℕ) (hT : Prm.T = T) (hT1 : 1 ≤ T) (V0 : MState)
    (hD : DInv18 hn Prm d m β yh D0 0 0 V0) :
    ∃ c u, DetRun (prog18 k) c V0 u ∧ c ≤ T * Br18 n k d m ∧ u.core.pc = aF18 k ∧ u.output = none ∧
      u.durations = D0 ∧ ∀ Q : HIdx n k, decode n k (haltSt u 12) (Q.1, 0) = alg5Iter (Fhg d β m yh) T Q := by sorry
end LindbladStructLearn.Mach.B
