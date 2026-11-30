-- Prove2me | Theorems.hex_70.hex_3b.Thm_LindbladStructLearn_Mach_B_INCEXC_run
-- name    : LindbladStructLearn.Mach.B.INCEXC_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:43:51.140639+00:00
-- url     : https://prove2.me/theorems/703b3fcb-835a-4c38-b593-4d67dc24cda6
-- title:
--   Include/exclude branching step of the cluster search
-- statement:
--   The routine `INCEXC` performs the branching step of the depth-first enumeration of connected clusters: from the search frame for state $\sigma$ with first frontier element $f$, it writes the *exclude* frame $\mathrm{excS}(\sigma,f)$ in place and the *include* frame $\mathrm{incS}(\sigma,f,L)$ (with $L$ the new neighbours of $f$) directly above it, within `INCcost` steps, without touching memory outside the two frames and the neighbour buffer.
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
open LindbladStructLearn.Gibbs (St incS excS)
theorem INCEXC_run (y : MState) (k d m B : ℕ) (fr rA SC SB NLb : ℤ) (σ : St ℤ) (f : ℤ) (Ft : List ℤ)
    (hF : σ.F = f :: Ft)
    (h710 : y.core.ptrs 710 = fr) (h704 : y.core.ptrs 704 = ((3 + m + 2 * B : ℕ) : ℤ))
    (h712 : y.core.ptrs 712 = 3 + m) (h713 : y.core.ptrs 713 = 3 + m + B)
    (h740 : y.core.ptrs 740 = fr + 3) (h741 : y.core.ptrs 741 = σ.C.length)
    (h742 : y.core.ptrs 742 = fr + (3 + m)) (h743 : y.core.ptrs 743 = σ.F.length)
    (h744 : y.core.ptrs 744 = fr + (3 + m + B)) (h745 : y.core.ptrs 745 = σ.E.length)
    (h700 : y.core.ptrs 700 = rA) (h701 : y.core.ptrs 701 = SC) (h702 : y.core.ptrs 702 = SB)
    (h708 : y.core.ptrs 708 = NLb) (h10 : y.core.ptrs 10 = 0)
    (hfr : FrameAt y.intMem fr (3 + m) (3 + m + B) σ)
    (hcapI : CapOK m B (incS σ f (newLm y.intMem rA SC SB σ.C σ.F σ.E f)))
    (hcapE : CapOK m B (excS σ f))
    (hsz : 0 ≤ y.intMem (recOf rA f) ∧ y.intMem (recOf rA f) ≤ k)
    (hcnt : ∀ x ∈ sitesL y.intMem (recOf rA f), 0 ≤ y.intMem (SC + x) ∧ y.intMem (SC + x) ≤ d)
    (hNL : NLb + k * d ≤ fr)
    (hro : ∀ r : ℤ, 0 ≤ r → r ≤ k → recOf rA f + r < NLb)
    (hio : ∀ x ∈ sitesL y.intMem (recOf rA f), SC + x < NLb ∧ SB + x < NLb ∧
      ∀ j : ℤ, 0 ≤ j → j < y.intMem (SC + x) → y.intMem (SB + x) + j < NLb) :
    Runs INCEXC y (fun u => u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
      u.durations = y.durations ∧ (∀ q, q ∉ INCp → u.core.ptrs q = y.core.ptrs q) ∧
      u.core.ptrs 709 = y.core.ptrs 709 + 2 ∧ u.core.ptrs 710 = fr + 2 * ((3 + m + 2 * B : ℕ) : ℤ) ∧
      (∀ a, (a < fr ∨ fr + 2 * ((3 + m + 2 * B : ℕ) : ℤ) ≤ a) → (a < NLb ∨ NLb + k * d ≤ a) →
        u.intMem a = y.intMem a) ∧
      FrameAt u.intMem fr (3 + m) (3 + m + B) (excS σ f) ∧
      FrameAt u.intMem (fr + ((3 + m + 2 * B : ℕ) : ℤ)) (3 + m) (3 + m + B)
        (incS σ f (newLm y.intMem rA SC SB σ.C σ.F σ.E f)))
      (INCcost k d σ.C.length σ.F.length σ.E.length) := by sorry
end LindbladStructLearn.Mach.B
