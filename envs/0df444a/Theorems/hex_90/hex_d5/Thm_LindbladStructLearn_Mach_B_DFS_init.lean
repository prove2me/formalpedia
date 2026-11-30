-- Prove2me | Theorems.hex_90.hex_d5.Thm_LindbladStructLearn_Mach_B_DFS_init
-- name    : LindbladStructLearn.Mach.B.DFS_init
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:40:16.254641+00:00
-- url     : https://prove2.me/theorems/90d532a7-040b-5b4b-81b3-77e55e105134
-- title:
--   Initialisation of the cluster search
-- statement:
--   The set-up code of the cluster search writes the initial search frame (cluster $\{0\}$, frontier = neighbours of the root, nothing excluded), zeroes the accumulator, and establishes the invariant `MInv` with the abstract stack $[\mathrm{st0}]$ and value $0$, within `NEWLc + 14 frameS + 100` steps.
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
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
theorem DFS_init {s : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
    (H : DH s n k d m rA SC SB LCb NLb W STK β S) :
    Runs (sq (IN1 ++ ([NEWL] ++ (IN2 ++ ([GCP 716] ++ IN3))))) s
      (fun u => MInv s k d m LCb W STK [st0 0 (newLm s.intMem rA SC SB [0] [] [] 0)] 0 u)
      (NEWLc k d m + 14 * frameS k d m + 100) := by sorry
end LindbladStructLearn.Mach.B
