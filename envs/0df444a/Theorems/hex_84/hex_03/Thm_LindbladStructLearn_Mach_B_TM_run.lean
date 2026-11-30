-- Prove2me | Theorems.hex_84.hex_03.Thm_LindbladStructLearn_Mach_B_TM_run
-- name    : LindbladStructLearn.Mach.B.TM_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:39:55.700064+00:00
-- url     : https://prove2.me/theorems/8403c757-4b95-4376-a466-6417c376d960
-- title:
--   Truncated moment quotient routine
-- statement:
--   Given $N$ Pauli products (indexed by $w<N$) with a multiplication table $\tau$ (stored as $2\tau(w,i)$) and moment data, the routine `TM` computes the first $m$ moments $\mathrm{tr}(\sigma_PA^j)/j!$ and $\mathrm{tr}(A^j)/j!$ by repeated multiplication in the Pauli basis and then the coefficients of their quotient. It terminates within `TMcost l N m` steps, modifies only its own registers and scratch memory, and leaves in registers 545/546
--   $$\mathrm{cpx}(r_{545},r_{546})=\sum_{j<m}q_j,$$
--   where $q_j$ is the $j$-th coefficient of the power-series quotient $\big(\sum_j a_jw^j\big)/\big(\sum_j b_jw^j\big)$ of the two moment sequences.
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
theorem TM_run (y : MState) (l N m : ℕ) (τ : ℕ → ℕ → ℕ) (hlay : TMLay y l N m) (hN : 1 ≤ N)
    (h500 : y.core.ptrs 500 = l) (h501 : y.core.ptrs 501 = N) (h502 : y.core.ptrs 502 = m)
    (hτ : ∀ w < N, ∀ i < l, y.intMem (y.core.ptrs 506 + w * l + i) = 2 * τ w i ∧ τ w i < N) :
    Runs TM y (fun u => u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ∉ TMPtrs → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ∉ TMRegs → u.core.regs q = y.core.regs q) ∧
      (∀ a, (a < y.core.ptrs 503 ∨ y.core.ptrs 504 + 2 * N ≤ a) →
        (a < y.core.ptrs 509 ∨ y.core.ptrs 511 + 2 * m ≤ a) → u.core.mem a = y.core.mem a) ∧
      cpx (u.core.regs 545) (u.core.regs 546) =
        ∑ j ∈ Finset.range m, LindbladStructLearn.Gibbs.qcoef (ncM y l N τ) (zcM y l N τ) j)
      (TMcost l N m) := by sorry
end LindbladStructLearn.Mach.B
