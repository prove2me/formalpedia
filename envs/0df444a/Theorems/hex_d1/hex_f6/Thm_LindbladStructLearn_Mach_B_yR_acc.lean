-- Prove2me | Theorems.hex_d1.hex_f6.Thm_LindbladStructLearn_Mach_B_yR_acc
-- name    : LindbladStructLearn.Mach.B.yR_acc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:20:57.428641+00:00
-- url     : https://prove2.me/theorems/d1f6c49f-fce5-48cc-9ccf-b2733e3f6a9b
-- title:
--   Accuracy of the Phase-I Gibbs estimates
-- statement:
--   If every Phase-I estimate is within $\beta\eta/8$ of the local Fourier coefficient of the Gibbs replacement channel, with $\eta=\varepsilon/(5\cdot4^k)$, then the scaled estimates $\hat y_Q=4^{|Q|}\hat E_Q$ read by the rounds satisfy
--   $$|\hat y_Q-\mathrm{tr}(\sigma_Q\rho_\beta)|\le\beta\varepsilon/40\quad\text{for every }k\text{-local }Q.$$
--   This is eq. (5.193) of the source.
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
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511 LindbladStructLearn.FourierAux
theorem yR_acc {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (H : MState) (hrec : RecMem n k H.intMem (H.core.ptrs 12)) (β ε : ℝ) (hβ : 0 < β)
    (hε : 0 < ε) (lam : HIdx n k → ℂ)
    (hgood : ∀ jr < Kc k n, validD k (Dseq k n jr) →
      ‖Ehat k H jr - locFourier (gibbsChannel β lam) (pairOf n k (Dseq k n jr))‖ ≤ β * (ε / (5 * 4 ^ k)) / 8) :
    ∀ Q : HIdx n k, ‖yR hn H.core.mem (H.core.ptrs 12) Q - Ex β lam Q‖ ≤ β * ε / 40 := by sorry
end LindbladStructLearn.Mach.B
