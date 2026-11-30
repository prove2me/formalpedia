-- Prove2me | Theorems.hex_d4.hex_36.Thm_LindbladStructLearn_Mach_B_reach_main18
-- name    : LindbladStructLearn.Mach.B.reach_main18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:34:36.462329+00:00
-- url     : https://prove2.me/theorems/d43623b0-0f6d-40e5-858d-4eca4bee700e
-- title:
--   Every run of the 5.18 learner halts in time
-- statement:
--   Under the hypotheses of Theorem 5.18 (with $0<\varepsilon<1$), every configuration reachable in $N\ge N_{\mathrm{tot}}$ steps is halted, has work at most $N_{\mathrm{tot}}$, and its list of experiment durations consists of $M$ copies of $\beta$, where $M$ is the number of Phase-I experiments (copies of the Gibbs state).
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
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
open LindbladStructLearn.Gibbs
open Classical in
theorem reach_main18 {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d : ℕ) (β ε δ : ℝ) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8)) (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (evo : ℝ → Super (Qubits n) (Qubits n))
    (N : ℕ) (hNt : Ntot18 k n d β ε δ ≤ N) (s : MState) (hs : Reach (prog18 k) n evo N (s18 n d β ε δ) s) :
    Halted s ∧ s.work ≤ Ntot18 k n d β ε δ ∧
      s.durations = List.replicate (Mval k n β (ε / (5 * 4 ^ k)) δ) β := by sorry
end LindbladStructLearn.Mach.B
