-- Prove2me | Theorems.hex_67.hex_48.Thm_LindbladStructLearn_Mach_B_ZINV_run
-- name    : LindbladStructLearn.Mach.B.ZINV_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:58:12.846196+00:00
-- url     : https://prove2.me/theorems/6748db54-c3b0-4d61-bd60-a60790d9da10
-- title:
--   Zeroing the factors of oversized records
-- statement:
--   The statement `ZINV` sets the factor cell of every record whose size cell exceeds $k$ to $0$ and leaves all other memory, pointers below 300, output and durations unchanged, within $10+12K$ steps.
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
theorem ZINV_run (k K : ℕ) (x : MState) (p : ℤ) (h12 : x.core.ptrs 12 = p) (hp : 36 ≤ p)
    (h14 : x.core.ptrs 14 = K) (h18 : x.core.ptrs 18 = 3 * k + 3) (h46 : x.core.ptrs 46 = k) :
    Runs ZINV x (fun u => u.intMem = x.intMem ∧ u.output = x.output ∧ u.durations = x.durations ∧
      (∀ q, q < 300 → u.core.ptrs q = x.core.ptrs q) ∧
      (∀ jr < K, u.core.mem (bkA jr) = if x.intMem (recA k p jr) ≤ k then x.core.mem (bkA jr) else 0) ∧
      (∀ z, (∀ jr < K, z ≠ bkA jr) → u.core.mem z = x.core.mem z)) (ZINVcost K) := by sorry
end LindbladStructLearn.Mach.B
