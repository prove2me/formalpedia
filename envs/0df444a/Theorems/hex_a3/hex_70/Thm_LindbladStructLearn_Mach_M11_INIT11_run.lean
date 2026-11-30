-- Prove2me | Theorems.hex_a3.hex_70.Thm_LindbladStructLearn_Mach_M11_INIT11_run
-- name    : LindbladStructLearn.Mach.M11.INIT11_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:53:12.690231+00:00
-- url     : https://prove2.me/theorems/a3709118-2f5d-4cd0-9d1f-2a65d41a0dd0
-- title:
--   Initialization of the refinement loop
-- statement:
--   The program runs on the log-cost RAM model of the mission: a state $s$ has integer pointer registers $s.\mathrm{ptrs}$, real registers, an integer memory $s.\mathrm{intMem}$ and a real memory $s.\mathrm{mem}$; complex numbers are stored in two consecutive real cells ($\mathrm{rdC}$ reads them). `Exec2 S s s' m` means that the straight-line/loop statement $S$ runs from $s$ to $s'$ in $m$ steps, and `Runs S s Φ m` means it terminates within $m$ steps in a state satisfying $\Phi$. The context `UCtx k n p t s` records the invariant register contents during the update phase: the problem constants $n,k$, the record base pointer $p$, the time $t$, the lookup tables and the integer record memory (`RecMem`).
--
--   Let $s$ have the program constants in its registers, record base $p\ge36$, $\eta$ in real cell $2$ and the number of rounds $T$ in integer cell $1$. Then `INIT11 k` terminates within $\mathrm{initCost11}(k,n,K,T)$ steps in a state $u$ with: the record-zone descriptors in integer cells $-2,-3$, the lookup tables of the update passes built (`TabsOK`), the round counter $0$, every backup and estimate cell equal to $0$ (initial estimate $x^{(0)}=0$), and the precisions
--   $$\tau_0=\eta\,C_1c_0\,2^{T}\cdot\frac{1}{800\cdot16^k},\qquad \rho_0=\eta\,C_1c_0\,2^{T}\cdot\frac14$$
--   in real cells $-2,-3$; the nonnegative integer and real cells (apart from the estimate cells) and the low registers are unchanged.
--
--   With $\eta=\eta_{11}$ these precisions are $g/(800\cdot16^kd)$ and $g/(4d)$, the round-$0$ values of Algorithm 4.
--
--   **Formalization Note** This lemma is one step of the machine-level proof of Theorem 1.1 for the program `prog11 k`, which implements Algorithm 4 with the rooted-Ursell error map `FKhat`. The machine model (`MState`, `Exec2`, `Runs`, `DetRun`, `Reach`, `mass`, `wexp`), the program and its memory layout (record addresses `recA`, scratch cells `scC`, mask buffer `mbC`, backup cells `bkC`) and the specification functions are defined in `Definitions.Def_LindbladStructLearn_Learner11` and the definition files it imports. Throughout, a record index $j<K=K_c(k,n)$ enumerates digit vectors $D_j$ (`Dseq`) that encode Pauli pairs $Q_j=$ `pairOf` $D_j$ of support size at most $k$; `isIdxD` singles out the records that encode an index pair ($Q_{j,1}\neq I$).
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Theorem 1.1 and Algorithm 4 (Section 5), implemented on the mission's log-cost RAM model; corrected via the rooted Ursell transform (see the mission discussion)

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem INIT11_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (s : MState) (p : ℤ) (η : ℝ) (T : ℕ)
    (h0 : s.core.ptrs 0 = n) (h10 : s.core.ptrs 10 = 0) (h12 : s.core.ptrs 12 = p)
    (h14 : s.core.ptrs 14 = Kc k n) (h18 : s.core.ptrs 18 = 3 * k + 3) (h46 : s.core.ptrs 46 = k)
    (hp : 36 ≤ p) (hη : s.core.mem 2 = η) (hT : s.intMem 1 = T) :
    ∃ u m, Exec2 (INIT11 k) s u m ∧ m ≤ initCost11 k n (Kc k n) T ∧
      u.intMem (-2) = Dn k n p ∧ u.intMem (-3) = n + k + 6 ∧ TabsOK k n u.intMem ∧ u.intMem (-1) = 0 ∧
      (∀ jr < Kc k n, rdC u (bkC k n p jr) = 0 ∧ rdC u (recA k p jr + 3 * k + 1) = 0) ∧
      u.core.mem (-2) = η * (C1K11 k * c0K11 k) * 2 ^ T * (1 / (800 * 16 ^ k)) ∧
      u.core.mem (-3) = η * (C1K11 k * c0K11 k) * 2 ^ T * (1 / 4) ∧
      (∀ w, 0 ≤ w → u.intMem w = s.intMem w) ∧
      (∀ w, 0 ≤ w → (∀ jr < Kc k n, w ≠ recA k p jr + 3 * k + 1 ∧ w ≠ recA k p jr + 3 * k + 2) →
        u.core.mem w = s.core.mem w) ∧
      (∀ q < 400, u.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, u.core.regs q = s.core.regs q) := by sorry
end LindbladStructLearn.Mach.M11
