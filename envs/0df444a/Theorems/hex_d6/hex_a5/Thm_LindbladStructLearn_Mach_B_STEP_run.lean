-- Prove2me | Theorems.hex_d6.hex_a5.Thm_LindbladStructLearn_Mach_B_STEP_run
-- name    : LindbladStructLearn.Mach.B.STEP_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:21:07.779317+00:00
-- url     : https://prove2.me/theorems/d6a5618c-4846-4e45-9c34-4f7c13b96756
-- title:
--   One step of the depth-first cluster search
-- statement:
--   One iteration `STEP` of the explicit-stack depth-first search over connected clusters containing the root: it pops the top search state and either records a finished cluster (leaf), discards an over-size state, or branches into include/exclude states. It preserves the machine invariant `MInv`, which ties the memory stack to the abstract stack and accumulated value of the pure search `dstep`, within `STEPb k d m` steps.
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
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
theorem STEP_run {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
    (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) (σ : St ℤ) (rest : List (St ℤ)) (a : ℂ) (u : MState)
    (hI : MInv s0 k d m LCb W STK (σ :: rest) a u)
    (hgs : ∀ τ ∈ σ :: rest, Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m τ ∧ PrS τ)
    (hgn : ∀ τ ∈ (LindbladStructLearn.Gibbs.dstep m (nLf s0.intMem rA SC SB) (gF n s0.intMem s0.core.mem k β rA m) (σ :: rest, a)).1,
      Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m τ ∧ PrS τ) :
    Runs STEP u (fun u' => MInv s0 k d m LCb W STK
      (LindbladStructLearn.Gibbs.dstep m (nLf s0.intMem rA SC SB) (gF n s0.intMem s0.core.mem k β rA m) (σ :: rest, a)).1
      (LindbladStructLearn.Gibbs.dstep m (nLf s0.intMem rA SC SB) (gF n s0.intMem s0.core.mem k β rA m) (σ :: rest, a)).2 u')
      (STEPb k d m) := by sorry
end LindbladStructLearn.Mach.B
