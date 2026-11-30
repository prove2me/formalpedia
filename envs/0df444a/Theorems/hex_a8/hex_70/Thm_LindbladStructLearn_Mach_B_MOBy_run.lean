-- Prove2me | Theorems.hex_a8.hex_70.Thm_LindbladStructLearn_Mach_B_MOBy_run
-- name    : LindbladStructLearn.Mach.B.MOBy_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:39:49.408176+00:00
-- url     : https://prove2.me/theorems/a8700382-a749-4e25-9116-8b3c92dd1aa5
-- title:
--   One iteration of the Möbius loop
-- statement:
--   One iteration of the Möbius loop `MOB`, for the subset with index $y<2^l$: it loads the restricted product tables of the subset, runs the truncated-moment routine `TM`, multiplies the result by the sign $(-1)^{l-|Y|}$ and adds it to the accumulator, preserving the loop invariant `MOBInv` from $y$ to $y+1$ within the stated number of steps.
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
theorem MOBy_run (s : MState) (l m : ℕ) (BT TG W CF : ℤ) (τ : ℕ → ℕ → ℕ)
    (h601 : s.core.ptrs 601 = l) (h650 : s.core.ptrs 650 = 2 ^ l)
    (h633 : s.core.ptrs 633 = BT) (h634 : s.core.ptrs 634 = TG) (h10 : s.core.ptrs 10 = 0)
    (h670 : s.core.ptrs 670 = W) (h671 : s.core.ptrs 671 = W + 2 * 2 ^ l) (h672 : s.core.ptrs 672 = W + 4 * 2 ^ l)
    (h673 : s.core.ptrs 673 = W + 8 * 2 ^ l) (h674 : s.core.ptrs 674 = W + 8 * 2 ^ l + 2 ^ l * l)
    (h675 : s.core.ptrs 675 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l)
    (h676 : s.core.ptrs 676 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 2 * m)
    (h677 : s.core.ptrs 677 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 4 * m)
    (h679 : s.core.ptrs 679 = CF) (hCF : W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ CF)
    (h601r : s.core.regs 601 = 0)
    (hBT : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (hτ : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (TG + w * l + i) = 2 * τ w i ∧ τ w i < 2 ^ l)
    (y : ℕ) (hy : y < 2 ^ l) (t : MState) (ht : MOBInv s l m BT W CF τ y t) :
    Runs MOBy t (MOBInv s l m BT W CF τ (y + 1)) (l * 15 + 21 + TMcost l (2 ^ l) m) := by sorry
end LindbladStructLearn.Mach.B
