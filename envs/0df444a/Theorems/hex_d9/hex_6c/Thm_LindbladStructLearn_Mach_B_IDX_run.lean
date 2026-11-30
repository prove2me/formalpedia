-- Prove2me | Theorems.hex_d9.hex_6c.Thm_LindbladStructLearn_Mach_B_IDX_run
-- name    : LindbladStructLearn.Mach.B.IDX_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:19:05.099942+00:00
-- url     : https://prove2.me/theorems/d96ca6fc-04a1-5907-a506-d22ef6c60be5
-- title:
--   Site index and degree check
-- statement:
--   The routine `IDX` builds, for each qubit $x<n$, the list of active records whose support contains $x$ (counts at `SC`, offsets at `SB`, entries at `LST`), and sets a flag that is $0$ exactly when every qubit lies in at most $d$ active terms (`degOK`). When the check passes, the index is correct. It terminates within $21n+23+K(22k+40)$ steps.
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
theorem IDX_run (t : MState) (n k K d : ℕ) (p SC SB LST : ℤ)
    (h0 : t.core.ptrs 0 = n) (h10 : t.core.ptrs 10 = 0) (h12 : t.core.ptrs 12 = p) (h14 : t.core.ptrs 14 = K)
    (h18 : t.core.ptrs 18 = 3 * k + 3) (h850 : t.core.ptrs 850 = SC) (h851 : t.core.ptrs 851 = SB)
    (h852 : t.core.ptrs 852 = LST) (h853 : t.core.ptrs 853 = d)
    (hSC : SC = recA k p K) (hSB : SB = SC + n) (hLST : LST = SB + n)
    (hwf : ∀ jr < K, actR k t.core.mem p jr → RecWF18 n k t.intMem (recA k p jr)) :
    Runs IDX t (fun u => u.core.mem = t.core.mem ∧
      (∀ r, r ≠ 874 → r ≠ 875 → r ≠ 876 → r ≠ 877 → u.core.regs r = t.core.regs r) ∧
      (∀ q, q ∉ IDXp → u.core.ptrs q = t.core.ptrs q) ∧ (∀ a, a < SC → u.intMem a = t.intMem a) ∧
      u.core.ptrs 830 = (if degOK n k K d t.intMem t.core.mem p then 0 else 1) ∧
      (degOK n k K d t.intMem t.core.mem p → ∀ x : ℤ, 0 ≤ x → x < n →
        u.intMem (SC + x) = cntA k K t.intMem t.core.mem p x ∧ u.intMem (SB + x) = LST + x * d ∧
        ∀ i : ℕ, i < cntA k K t.intMem t.core.mem p x →
          u.intMem (LST + x * d + i) = (entL18 k K t.intMem t.core.mem p x)[i]!))
      (n * 21 + 23 + K * (k * 22 + 40)) := by sorry
end LindbladStructLearn.Mach.B
