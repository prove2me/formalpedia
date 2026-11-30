-- Prove2me | Theorems.hex_bc.hex_5d.Thm_LindbladStructLearn_Mach_B_post18
-- name    : LindbladStructLearn.Mach.B.post18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:37:15.623092+00:00
-- url     : https://prove2.me/theorems/bc5d2d85-4281-5850-864b-fe9bce6345e2
-- title:
--   Classical part of the 5.18 learner
-- statement:
--   After Phase I, the learner runs set-up and all $T=\lceil\log_2(1/\varepsilon)\rceil$ rounds deterministically within the post-Phase-I budget, halts with durations unchanged, and its decoded output is the $T$-th iterate of Algorithm 5 with the estimates $\hat y$ and truncation order $m=\mathrm{mOf}$; moreover $v_T(m)\le\beta\varepsilon/40$.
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
theorem post18 {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d : ℕ) (β ε δ : ℝ) (hβ0 : 0 < β) (hε : 0 < ε) (hε1 : ε < 1)
    (hR : 2 ≤ Rt18 k d β) (H : MState) (hS : SInv n k (prmOf k n d β (ε / (5 * 4 ^ k)) δ) H) :
    ∃ c u, DetRun (prog18 k) c (resume (aI18 k) H) u ∧ c + 1 ≤ Npost18 k n d β ε ∧
      u.output = none ∧ (prog18 k)[u.core.pc]? = some (.halt 12) ∧ u.durations = H.durations ∧
      (∀ Q : HIdx n k, decode n k (haltSt u 12) (Q.1, 0) =
        alg5Iter (Fhg d β (mOf k d β ε) (yR hn H.core.mem (H.core.ptrs 12))) (T13 ε) Q) ∧
      vT18 k d β (mOf k d β ε) ≤ β * ε / 40 := by sorry
end LindbladStructLearn.Mach.B
