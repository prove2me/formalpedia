-- Prove2me | Theorems.hex_cb.hex_53.Thm_LindbladStructLearn_Mach_B_MOB_run
-- name    : LindbladStructLearn.Mach.B.MOB_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:17:52.491929+00:00
-- url     : https://prove2.me/theorems/cb534384-3fc7-5238-a14c-19f975a5faf4
-- title:
--   Möbius loop over subsets of a cluster
-- statement:
--   The loop `MOB` runs over all $2^l$ subsets $Y$ of a cluster of $l$ terms (encoded by bit tables `BT`), and for each subset calls the truncated-moment routine `TM` on the restricted Pauli products, with sign $(-1)^{l-|Y|}$. It terminates within $2^l\,(16l+40+\mathrm{TMcost}(l,2^l,m))+6$ steps and accumulates $\sum_{Y}(-1)^{l-|Y|}\sum_{j<m}q_j(Y)$, where $q_j(Y)$ is the $j$-th coefficient of the quotient of the two moment series computed by `TM`.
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
theorem MOB_run (s : MState) (l m : ℕ) (BT TG W CF : ℤ) (τ : ℕ → ℕ → ℕ)
    (h601 : s.core.ptrs 601 = l) (h650 : s.core.ptrs 650 = 2 ^ l) (h502 : s.core.ptrs 502 = m)
    (h633 : s.core.ptrs 633 = BT) (h634 : s.core.ptrs 634 = TG) (h10 : s.core.ptrs 10 = 0)
    (h670 : s.core.ptrs 670 = W) (h671 : s.core.ptrs 671 = W + 2 * 2 ^ l) (h672 : s.core.ptrs 672 = W + 4 * 2 ^ l)
    (h673 : s.core.ptrs 673 = W + 8 * 2 ^ l) (h674 : s.core.ptrs 674 = W + 8 * 2 ^ l + 2 ^ l * l)
    (h675 : s.core.ptrs 675 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l)
    (h676 : s.core.ptrs 676 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 2 * m)
    (h677 : s.core.ptrs 677 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 4 * m)
    (h679 : s.core.ptrs 679 = CF) (hCF : W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ CF)
    (h601r : s.core.regs 601 = 0)
    (hBT : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (hτ : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (TG + w * l + i) = 2 * τ w i ∧ τ w i < 2 ^ l) :
    Runs MOB s (fun u => u.intMem = s.intMem ∧ u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ MOBp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ MOBr → u.core.regs q = s.core.regs q) ∧
      (∀ a, (a < W ∨ W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ a) → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 602) (u.core.regs 603) =
        ∑ y ∈ Finset.range (2 ^ l), (sgnY l y : ℂ) * ∑ j ∈ Finset.range m,
          LindbladStructLearn.Gibbs.qcoef
            (ncG l (2 ^ l) (cyv s.core.mem CF y) (fun w i => s.core.mem (W + 8 * 2 ^ l + w * l + i)) τ
              (fun v => cAt s.core.mem (W + 4 * 2 ^ l + 4 * v + 2)))
            (ncG l (2 ^ l) (cyv s.core.mem CF y) (fun w i => s.core.mem (W + 8 * 2 ^ l + w * l + i)) τ
              (fun v => cAt s.core.mem (W + 4 * 2 ^ l + 4 * v))) j)
      (2 ^ l * (l * 16 + 40 + TMcost l (2 ^ l) m) + 6) := by sorry
end LindbladStructLearn.Mach.B
