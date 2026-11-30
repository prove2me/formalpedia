-- Prove2me | Theorems.hex_7a.hex_a1.Thm_LindbladStructLearn_Mach_B_LEAFC_run
-- name    : LindbladStructLearn.Mach.B.LEAFC_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:21:00.193717+00:00
-- url     : https://prove2.me/theorems/7aa15ebe-4c4c-401b-80ec-cd4cbe0ea51e
-- title:
--   Leaf call of the cluster search
-- statement:
--   When the search reaches a complete cluster $C=\{0\}\cup C_t$ (the root together with the records $C_t$), the routine `LEAFC` copies $C_t$ into the leaf buffer, runs the leaf routine and adds the Möbius weight to the search accumulator:
--   $$\mathrm{acc}'=\mathrm{acc}+\mathrm{Wt}\big(T_m(\cdot)\big)(C_t),$$
--   within `LEAFcost k |C_t| m + 7|C_t| + 12` steps.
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
theorem LEAFC_run {n : ℕ} (y : MState) (k m : ℕ) (fr rA LCb W : ℤ) (β : ℝ) (Ct : List ℤ)
    (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ)
    (h740 : y.core.ptrs 740 = fr + 3) (h741 : y.core.ptrs 741 = Ct.length + 1)
    (h707 : y.core.ptrs 707 = LCb) (h700 : y.core.ptrs 700 = rA) (h706 : y.core.ptrs 706 = W)
    (h703 : y.core.ptrs 703 = m)
    (h10 : y.core.ptrs 10 = 0) (h11 : y.core.ptrs 11 = 1) (h18 : y.core.ptrs 18 = 3 * k + 3)
    (h45 : y.core.ptrs 45 = 2) (h46 : y.core.ptrs 46 = k) (h47 : y.core.ptrs 47 = 4)
    (h600r : y.core.regs 600 = β)
    (hC : ∀ i < Ct.length, y.intMem (fr + 3 + 1 + i) = Ct[i]!)
    (hlay : 36 ≤ LCb ∧ LCb + Ct.length ≤ W ∧ W + LEAFi k Ct.length ≤ fr)
    (hi0 : ∀ a < LCb, y.intMem a = im0 a) (hm0 : ∀ a < W, y.core.mem a = mem0 a)
    (hT : LindbladStructLearn.Mach.A1.Tab im0) (hnd : Ct.Nodup) (h0 : (0 : ℤ) ∉ Ct)
    (hrec : ∀ q ∈ rA :: Ct, RecBelow im0 k q LCb ∧ q + 3 * k + 2 < W)
    (hsite : ∀ q ∈ rA :: Ct, ∀ x ∈ sitesL im0 q, 0 ≤ x ∧ x < n)
    (hlet : ∀ q ∈ rA :: Ct, ∀ r : ℤ, 0 ≤ r → r < im0 q →
      1 ≤ im0 (q + 1 + k + r) ∧ im0 (q + 1 + k + r) ≤ 3) :
    Runs LEAFC y (fun u => u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ∉ LCp → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ∉ LEAFr → q ≠ 700 → q ≠ 701 → u.core.regs q = y.core.regs q) ∧
      (∀ a, (a < LCb ∨ W + LEAFi k Ct.length ≤ a) → u.intMem a = y.intMem a) ∧
      (∀ a, (a < W ∨ W + LEAFm Ct.length m ≤ a) → u.core.mem a = y.core.mem a) ∧
      cpx (u.core.regs 700) (u.core.regs 701) = cpx (y.core.regs 700) (y.core.regs 701) +
        LindbladStructLearn.Gibbs.Wt (LindbladStructLearn.Gibbs.Tm (LindbladStructLearn.Gibbs.recP (n := n) im0 k rA)
          (LindbladStructLearn.Gibbs.recP im0 k) (zF mem0 k β) m) ((0 :: Ct).toFinset.erase 0))
      (LEAFcost k Ct.length m + 7 * Ct.length + 12) := by sorry
end LindbladStructLearn.Mach.B
