-- Prove2me | Theorems.hex_ae.hex_d4.Thm_LindbladStructLearn_Mach_B_ROUND18_run
-- name    : LindbladStructLearn.Mach.B.ROUND18_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:17:56.576569+00:00
-- url     : https://prove2.me/theorems/aed4980a-a52e-5857-a155-66e120e09a5d
-- title:
--   One classical round ROUND18
-- statement:
--   The statement `ROUND18`, started in a state with the persistent round layout `RLay`, terminates within `ROUNDcost` steps, leaves the output, durations, program counter and all memory below the scratch region unchanged except the value cells of the records, and writes for each record $jr<K$
--   $$\mathrm{cpx}(\text{value cell of }jr)=\begin{cases}\hat F_{jr}=\dfrac{T_m(x)_{P_{jr}}-4^{|P_{jr}|}\hat E_{jr}}{-i\beta}&\text{if the record is active and the degree check passes},\\ 0&\text{otherwise.}\end{cases}$$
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
theorem ROUND18_run (s : MState) (n k K d m : ℕ) (β : ℝ) (hL : RLay n k K d m β s)
    (hwf : ∀ jr < K, facR s.core.mem jr ≠ 0 → RecWF18 n k s.intMem (recA k (s.core.ptrs 12) jr))
    (hact : ∀ jr < K, actR k s.core.mem (s.core.ptrs 12) jr → facR s.core.mem jr ≠ 0) :
    Runs ROUND18 s (fun u => u.output = s.output ∧ u.durations = s.durations ∧ u.core.pc = s.core.pc ∧
      (∀ q, q ∉ ROUNDp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ ROUNDr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a < s.intMem (-2) → u.intMem a = s.intMem a) ∧
      (∀ a, a < s.intMem (-14) →
        (∀ jr < K, a ≠ recA k (s.core.ptrs 12) jr + 3 * k + 1 ∧ a ≠ recA k (s.core.ptrs 12) jr + 3 * k + 2) →
        u.core.mem a = s.core.mem a) ∧
      ∀ jr < K, cAt u.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 1) =
        if facR s.core.mem jr ≠ 0 ∧ degOK n k K d s.intMem s.core.mem (s.core.ptrs 12) then
          FhR n k K m s.intMem s.core.mem (s.core.ptrs 12) β jr else 0)
      (ROUNDcost n k K d m) := by sorry
end LindbladStructLearn.Mach.B
