-- Prove2me | Theorems.hex_ce.hex_10.Thm_LindbladStructLearn_Mach_B_round18_step
-- name    : LindbladStructLearn.Mach.B.round18_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:27:43.324857+00:00
-- url     : https://prove2.me/theorems/ce100950-7ece-4f9a-9f6c-a4b6c753920d
-- title:
--   One round of Algorithm 5 on the machine
-- statement:
--   If the round invariant `DInv18` holds for round $j<T$ with current iterate $x$, then within $\mathrm{ROUNDcost}+\mathrm{updCost}+2$ steps the machine reaches either the invariant for round $j+1$ with iterate
--   $$x'=\mathrm{Round}_{2^{-j}/4}\big(x-\hat F_g(x)\big),$$
--   or, if $j+1=T$, the final halting position with decoded output equal to $x'$. Here $\hat F_g$ is the estimate $\hat F$ gated by the degree check.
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
theorem round18_step {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (Prm : RParams) (d m : ℕ) (β : ℝ) (yh : HIdx n k → ℂ)
    (D0 : List ℝ) (T : ℕ) (hT : Prm.T = T) (j : ℕ) (hj : j < T) (x : HIdx n k → ℂ) (V : MState)
    (hD : DInv18 hn Prm d m β yh D0 j x V) (x' : HIdx n k → ℂ)
    (hx' : x' = roundVec ((1 / 2 ^ j : ℝ) / 4) (x - Fhg d β m yh j x)) :
    ∃ c u, DetRun (prog18 k) c V u ∧ c ≤ ROUNDcost n k (Kc k n) d m + updCost (Kc k n) + 2 ∧
      ((j + 1 < T ∧ DInv18 hn Prm d m β yh D0 (j + 1) x' u) ∨
       (j + 1 = T ∧ u.core.pc = aF18 k ∧ u.output = none ∧ u.durations = D0 ∧
        ∀ Q : HIdx n k, decode n k (haltSt u 12) (Q.1, 0) = x' Q)) := by sorry
end LindbladStructLearn.Mach.B
