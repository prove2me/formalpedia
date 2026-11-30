-- Prove2me | Theorems.hex_bc.hex_f5.Thm_LindbladStructLearn_Mach_M11_PASS4_run
-- name    : LindbladStructLearn.Mach.M11.PASS4_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:51:01.312072+00:00
-- url     : https://prove2.me/theorems/bcf57902-49c2-4d62-824b-331df5d0bdde
-- title:
--   Fourth update pass: rounding and writing back the new estimate
-- statement:
--   The program runs on the log-cost RAM model of the mission: a state $s$ has integer pointer registers $s.\mathrm{ptrs}$, real registers, an integer memory $s.\mathrm{intMem}$ and a real memory $s.\mathrm{mem}$; complex numbers are stored in two consecutive real cells ($\mathrm{rdC}$ reads them). `Exec2 S s s' m` means that the straight-line/loop statement $S$ runs from $s$ to $s'$ in $m$ steps, and `Runs S s Φ m` means it terminates within $m$ steps in a state satisfying $\Phi$. The context `UCtx k n p t s` records the invariant register contents during the update phase: the problem constants $n,k$, the record base pointer $p$, the time $t$, the lookup tables and the integer record memory (`RecMem`).
--
--   Assume `UCtx k n p t s`. Then `PASS4` terminates within $K(8k+54)+4$ steps in a state $u$ with the same context, integer memory, output and durations, such that for every record $j<K$ both the backup cell $\mathrm{bk}(j)$ and the estimate cells of the record hold
--   $$X_j=\mathrm{round}_\rho\big(\mathrm{bk}(j)-W_j\big)\ \text{ if $j$ is an index record},\qquad X_j=0\ \text{otherwise},$$
--   where $W_j$ is the accumulator $\mathrm{sc}(j)+4$ and $\rho$ is the content of the real cell $-3$. No other real cell changes.
--
--   This is the final rounding step $x\leftarrow\mathrm{round}_\rho(x-A^{-1}\mathrm{round}_\tau\widehat F)$ of one round of Algorithm 4.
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
theorem PASS4_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t : ℝ) (s : MState) (hU : UCtx k n p t s) :
    Runs PASS4 s (fun u => UCtx k n p t u ∧ u.intMem = s.intMem ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q < 400, u.core.ptrs q = s.core.ptrs q) ∧
      (∀ q < 400, u.core.regs q = s.core.regs q) ∧
      (∀ j < Kc k n, u.core.mem (bkC k n p j) = (Xv k n p s j).1 ∧ u.core.mem (bkC k n p j + 1) = (Xv k n p s j).2 ∧
        u.core.mem (recA k p j + 3 * k + 1) = (Xv k n p s j).1 ∧
        u.core.mem (recA k p j + 3 * k + 2) = (Xv k n p s j).2) ∧
      (∀ w, (∀ j < Kc k n, w ≠ bkC k n p j ∧ w ≠ bkC k n p j + 1 ∧ w ≠ recA k p j + 3 * k + 1 ∧
        w ≠ recA k p j + 3 * k + 2) → u.core.mem w = s.core.mem w)) (Kc k n * (8 * k + 54) + 4) := by sorry
end LindbladStructLearn.Mach.M11
