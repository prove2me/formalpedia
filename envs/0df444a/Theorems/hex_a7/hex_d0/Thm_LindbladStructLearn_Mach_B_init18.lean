-- Prove2me | Theorems.hex_a7.hex_d0.Thm_LindbladStructLearn_Mach_B_init18
-- name    : LindbladStructLearn.Mach.B.init18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:42:22.034327+00:00
-- url     : https://prove2.me/theorems/a7d0ac62-d67d-461f-afd5-0acd79abf170
-- title:
--   From Phase I to round 0
-- statement:
--   After Phase I of the session learner (state invariant `SInv`), the set-up code `INIT18` reaches the round invariant `DInv18` for round $0$ with iterate $x=0$, scaled estimates $\hat y=4^{|Q|}\hat E_Q$ and truncation order $m=\mathrm{mOf}(k,d,\beta,\varepsilon)$, within the stated number of steps; moreover $v_T(m)\le\beta\varepsilon/40$.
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
open LindbladStructLearn.Mach.S13 (resume)
theorem init18 {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d : ℕ) (β ε δ : ℝ) (H : MState)
    (hS : SInv n k (prmOf k n d β (ε / (5 * 4 ^ k)) δ) H)
    (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε < 1) (hR : 2 ≤ Rt18 k d β) :
    ∃ c V, DetRun (prog18 k) c (resume (aI18 k) H) V ∧
      c ≤ initCost k (Kc k n) + ZINVcost (Kc k n) + PARAMcost k n (Kc k n) d β ε + 1 ∧
      DInv18 (k := k) hn (prmOf k n (T13 ε) β (ε / (5 * 4 ^ k)) δ) d (mOf k d β ε) β
        (yR hn H.core.mem (H.core.ptrs 12)) H.durations 0 0 V ∧
      vT18 k d β (mOf k d β ε) ≤ β * ε / 40 := by sorry
end LindbladStructLearn.Mach.B
