-- Prove2me | Theorems.hex_98.hex_4b.Thm_LindbladStructLearn_Mach_B_NEWL_run
-- name    : LindbladStructLearn.Mach.B.NEWL_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:39:45.130962+00:00
-- url     : https://prove2.me/theorems/984b5101-5d78-57a1-acbf-a8cc0a1552e4
-- title:
--   Neighbour-list routine of the cluster search
-- statement:
--   The routine `NEWL` of the depth-first cluster search computes, for a search state with current cluster $C$, frontier $F$ and excluded set $E$ and a chosen frontier element $f$, the list of records adjacent to $f$ (sharing a qubit with it, found through the site index) that are not yet in $C\cup F\cup E$, writes it at address `NL`, and terminates within the stated number of steps. The resulting list equals the pure function `newLm` and has length at most $L_s L_d$.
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
theorem NEWL_run (s : MState) (rA SC SB NL : ℤ) (f : ℤ) (C F E : List ℤ) (Ls Ld cap : ℕ)
    (h700 : s.core.ptrs 700 = rA) (h701 : s.core.ptrs 701 = SC) (h702 : s.core.ptrs 702 = SB)
    (h708 : s.core.ptrs 708 = NL) (h720 : s.core.ptrs 720 = f) (h10 : s.core.ptrs 10 = 0)
    (h741 : s.core.ptrs 741 = C.length) (h743 : s.core.ptrs 743 = F.length) (h745 : s.core.ptrs 745 = E.length)
    (hC : ∀ i < C.length, s.intMem (s.core.ptrs 740 + i) = C[i]!)
    (hF : ∀ i < F.length, s.intMem (s.core.ptrs 742 + i) = F[i]!)
    (hE : ∀ i < E.length, s.intMem (s.core.ptrs 744 + i) = E[i]!)
    (hsz : 0 ≤ s.intMem (recOf rA f) ∧ s.intMem (recOf rA f) ≤ Ls)
    (hcnt : ∀ x ∈ sitesL s.intMem (recOf rA f), 0 ≤ s.intMem (SC + x) ∧ s.intMem (SC + x) ≤ Ld)
    (hcap : Ls * Ld ≤ cap)
    (hCo : ∀ i < C.length, Out NL cap (s.core.ptrs 740 + i))
    (hFo : ∀ i < F.length, Out NL cap (s.core.ptrs 742 + i))
    (hEo : ∀ i < E.length, Out NL cap (s.core.ptrs 744 + i))
    (hro : ∀ r : ℤ, 0 ≤ r → r ≤ Ls → Out NL cap (recOf rA f + r))
    (hio : ∀ x ∈ sitesL s.intMem (recOf rA f), Out NL cap (SC + x) ∧ Out NL cap (SB + x) ∧
        ∀ j : ℤ, 0 ≤ j → j < s.intMem (SC + x) → Out NL cap (s.intMem (SB + x) + j)) :
    Runs NEWL s (fun u => u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q, q ∉ NEWLp → u.core.ptrs q = s.core.ptrs q) ∧
      (∀ a, (a < NL ∨ NL + cap ≤ a) → u.intMem a = s.intMem a) ∧
      u.core.ptrs 716 = (newLm s.intMem rA SC SB C F E f).length ∧
      (newLm s.intMem rA SC SB C F E f).length ≤ Ls * Ld ∧
      ∀ i < (newLm s.intMem rA SC SB C F E f).length,
        u.intMem (NL + i) = (newLm s.intMem rA SC SB C F E f)[i]!)
      (Ls * (Ld * ((C.length + F.length + E.length + cap) * 9 + 24 + 2) + 9 + 2) + 12) := by sorry
end LindbladStructLearn.Mach.B
