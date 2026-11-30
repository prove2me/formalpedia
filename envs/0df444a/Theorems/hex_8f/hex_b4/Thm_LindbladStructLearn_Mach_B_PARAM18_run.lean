-- Prove2me | Theorems.hex_8f.hex_b4.Thm_LindbladStructLearn_Mach_B_PARAM18_run
-- name    : LindbladStructLearn.Mach.B.PARAM18_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:55:58.525374+00:00
-- url     : https://prove2.me/theorems/8fb414c8-99c1-4bc0-b51a-e76659ff6e6c
-- title:
--   Parameter set-up PARAM18
-- statement:
--   The statement `PARAM18 k`, started after Phase I with $\beta$ and $\eta$ in memory, computes $T=\lceil\log_2(1/\varepsilon)\rceil$ (with $\varepsilon=5\cdot4^k\eta$), the truncation order $m=\mathrm{mOf}(k,d,\beta,\varepsilon)$ (the least $m\ge1$ with $v_T(m)\le\beta\varepsilon/40$) and the memory layout of the rounds (cells $-2,\dots,-14$ of integer memory, real cells 4–6), within `PARAMcost` steps, changing nothing else.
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
theorem PARAM18_run (s : MState) (n k K d : ℕ) (β η : ℝ) (hk : 1 ≤ k)
    (h0 : s.core.ptrs 0 = n) (h10 : s.core.ptrs 10 = 0) (h12 : 36 ≤ s.core.ptrs 12) (h14 : s.core.ptrs 14 = K)
    (h18 : s.core.ptrs 18 = 3 * k + 3) (h46 : s.core.ptrs 46 = k)
    (m1 : s.core.mem 1 = β) (m2 : s.core.mem 2 = η) (i1 : s.intMem 1 = d)
    (hβ : 0 < β) (hε : 0 < 5 * 4 ^ k * η) (hε1 : 5 * 4 ^ k * η < 1) (hR : 2 ≤ Rt18 k d β) :
    Runs (PARAM18 k) s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ PARAMp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ PARAMr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a ≠ 1 → (a < -14 ∨ -2 < a) → u.intMem a = s.intMem a) ∧
      (∀ a, a ≠ 4 → a ≠ 5 → a ≠ 6 → u.core.mem a = s.core.mem a) ∧
      u.intMem 1 = T13 (5 * 4 ^ k * η) ∧
      u.intMem (-2) = recA k (s.core.ptrs 12) K ∧ u.intMem (-3) = u.intMem (-2) + n ∧
      u.intMem (-4) = u.intMem (-3) + n ∧ u.intMem (-5) = d ∧ u.intMem (-6) = mOf k d β (5 * 4 ^ k * η) ∧
      u.intMem (-7) = u.intMem (-4) + n * d ∧ u.intMem (-8) = u.intMem (-7) + mOf k d β (5 * 4 ^ k * η) ∧
      u.intMem (-9) = u.intMem (-8) + k * d + 2 * K ∧
      u.intMem (-10) = u.intMem (-9) + LEAFi k (mOf k d β (5 * 4 ^ k * η)) ∧
      u.intMem (-11) = frameS k d (mOf k d β (5 * 4 ^ k * η)) ∧
      u.intMem (-12) = 3 + mOf k d β (5 * 4 ^ k * η) ∧
      u.intMem (-13) = 3 + mOf k d β (5 * 4 ^ k * η) + capB k d (mOf k d β (5 * 4 ^ k * η)) ∧
      u.intMem (-14) = u.intMem (-8) + k * d ∧
      u.core.mem 4 = β / 2 ∧ u.core.mem 5 = β ∧ u.core.mem 6 = 4 ∧
      1 ≤ mOf k d β (5 * 4 ^ k * η) ∧
      vT18 k d β (mOf k d β (5 * 4 ^ k * η)) ≤ β * (5 * 4 ^ k * η) / 40)
      (PARAMcost k n K d β (5 * 4 ^ k * η)) := by sorry
end LindbladStructLearn.Mach.B
