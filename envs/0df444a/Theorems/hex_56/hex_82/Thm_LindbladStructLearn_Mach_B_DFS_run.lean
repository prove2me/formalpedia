-- Prove2me | Theorems.hex_56.hex_82.Thm_LindbladStructLearn_Mach_B_DFS_run
-- name    : LindbladStructLearn.Mach.B.DFS_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:17:50.732065+00:00
-- url     : https://prove2.me/theorems/5682fb13-ca10-5100-a499-cac352ce2a35
-- title:
--   Cluster-expansion routine (full specification)
-- statement:
--   The depth-first cluster search routine `DFS`, started with the root record $r_A$, the active records $S$ (positive, distinct, well-formed, with sites in $[0,n)$ and letters in $\{1,2,3\}$), the site index and a valid memory layout, terminates within `DFScost k d m` steps and leaves in registers 700/701 the truncated expansion
--   $$T_m\big(P;\,\{Q_q\}_{q\in S},\,\tfrac{\beta}{2}\cdot\big),$$
--   modifying only the pointers in `DFSp`, registers in `DFSr`, integer memory above `LCb` and real memory above `W`. Here a *record* is the memory block describing one $k$-local Pauli term (its size, sites and letters), and $\mathrm{cpx}(a,b)=a+ib$.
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
theorem DFS_run (s : MState) (n k d m : ℕ) (hm : 1 ≤ m) (rA SC SB LCb NLb W STK : ℤ) (β : ℝ) (S : List ℤ)
    (h700 : s.core.ptrs 700 = rA) (h701 : s.core.ptrs 701 = SC) (h702 : s.core.ptrs 702 = SB)
    (h703 : s.core.ptrs 703 = m) (h704 : s.core.ptrs 704 = frameS k d m) (h705 : s.core.ptrs 705 = STK)
    (h706 : s.core.ptrs 706 = W) (h707 : s.core.ptrs 707 = LCb) (h708 : s.core.ptrs 708 = NLb)
    (h712 : s.core.ptrs 712 = 3 + m) (h713 : s.core.ptrs 713 = 3 + m + capB k d m)
    (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) (h18 : s.core.ptrs 18 = 3 * k + 3)
    (h45 : s.core.ptrs 45 = 2) (h46 : s.core.ptrs 46 = k) (h47 : s.core.ptrs 47 = 4)
    (h600r : s.core.regs 600 = β)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem) (hW : 36 ≤ W)
    (hS0 : ∀ q ∈ S, 0 < q) (hSnd : S.Nodup)
    (hrec : ∀ q ∈ rA :: S, RecBelow s.intMem k q LCb ∧ q + 3 * k + 2 < W)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ sitesL s.intMem q, 0 ≤ x ∧ x < n)
    (hlet : ∀ q ∈ rA :: S, ∀ r : ℤ, 0 ≤ r → r < s.intMem q →
      1 ≤ s.intMem (q + 1 + k + r) ∧ s.intMem (q + 1 + k + r) ≤ 3)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ siteEnt s.intMem SC SB x ↔ t ∈ S ∧ x ∈ sitesL s.intMem t)
    (hcnt : ∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ s.intMem (SC + x) ∧ s.intMem (SC + x) ≤ d)
    (hidxB : ∀ x : ℤ, 0 ≤ x → x < n → SC + x < LCb ∧ SB + x < LCb ∧ 0 ≤ s.intMem (SB + x) ∧
      ∀ j : ℤ, 0 ≤ j → j < s.intMem (SC + x) → s.intMem (SB + x) + j < LCb)
    (hlay : 36 ≤ LCb ∧ LCb + m ≤ NLb ∧ NLb + k * d ≤ W ∧ W + LEAFi k m ≤ STK) :
    Runs DFS s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ DFSp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ DFSr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a < LCb → u.intMem a = s.intMem a) ∧ (∀ a, a < W → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 700) (u.core.regs 701) =
        LindbladStructLearn.Gibbs.Tm (LindbladStructLearn.Gibbs.recP (n := n) s.intMem k rA)
          (LindbladStructLearn.Gibbs.recP s.intMem k) (zF s.core.mem k β) m S.toFinset)
      (DFScost k d m) := by sorry
end LindbladStructLearn.Mach.B
