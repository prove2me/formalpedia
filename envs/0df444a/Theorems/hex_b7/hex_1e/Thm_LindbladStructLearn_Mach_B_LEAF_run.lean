-- Prove2me | Theorems.hex_b7.hex_1e.Thm_LindbladStructLearn_Mach_B_LEAF_run
-- name    : LindbladStructLearn.Mach.B.LEAF_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:17:47.525713+00:00
-- url     : https://prove2.me/theorems/b71e0be4-0956-52c8-96e1-07f20d36954f
-- title:
--   Leaf routine: Möbius sum of truncated moments of one cluster
-- statement:
--   The routine `LEAF2` computes the contribution of one connected cluster to the truncated cluster expansion. Given the root record $r_A$ (a Pauli $P$), a list of $l$ cluster records $q_1,\dots,q_l$ (Paulis $Q_1,\dots,Q_l$ with couplings $z_i=\beta\,\mathrm{cpx}(\cdot)$ read from memory) and the truncation order $m$, the routine terminates within `LEAFcost k l m` steps, changes only its scratch registers and memory above $W$, and adds to the accumulator the Möbius weight
--   $$\mathrm{Wt}(X)=\sum_{Y\subseteq X}(-1)^{|X\setminus Y|}\,T_m(Y),\qquad X=\{q_1,\dots,q_l\},$$
--   where $T_m(Y)=\sum_{j<m}[w^j]\,\dfrac{\mathrm{tr}(\sigma_P e^{w\sum_{i\in Y}z_iQ_i})}{\mathrm{tr}(e^{w\sum_{i\in Y}z_iQ_i})}$ is the order-$m$ truncated quotient series.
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
theorem LEAF_run (s : MState) (k l m : ℕ) (LC rA W : ℤ) (β : ℝ)
    (h600 : s.core.ptrs 600 = LC) (h601 : s.core.ptrs 601 = l) (h602 : s.core.ptrs 602 = rA)
    (h603 : s.core.ptrs 603 = W) (h502 : s.core.ptrs 502 = m)
    (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) (h18 : s.core.ptrs 18 = 3 * k + 3)
    (h45 : s.core.ptrs 45 = 2) (h46 : s.core.ptrs 46 = k) (h47 : s.core.ptrs 47 = 4)
    (h600r : s.core.regs 600 = β)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem) (hW : 36 ≤ W)
    (hLC : 0 ≤ LC ∧ LC + l ≤ W) (hrA : RecBelow s.intMem k rA W)
    (hqs : ∀ q ∈ qsL s.intMem LC l, RecBelow s.intMem k q W)
    (hlet : ∀ q ∈ rA :: qsL s.intMem LC l, ∀ r : ℤ, 0 ≤ r → r < s.intMem q →
      0 ≤ s.intMem (q + 1 + k + r) ∧ s.intMem (q + 1 + k + r) ≤ 3)
    (hmem : ∀ q ∈ qsL s.intMem LC l, q + 3 * k + 2 < W) :
    Runs LEAF2 s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ LEAFp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ LEAFr → u.core.regs q = s.core.regs q) ∧
      (∀ a, (a < W ∨ W + LEAFi k l ≤ a) → u.intMem a = s.intMem a) ∧
      (∀ a, (a < W ∨ W + LEAFm l m ≤ a) → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 602) (u.core.regs 603) = leafVal s.intMem s.core.mem k l m β rA LC)
      (LEAFcost k l m) := by sorry
end LindbladStructLearn.Mach.B
