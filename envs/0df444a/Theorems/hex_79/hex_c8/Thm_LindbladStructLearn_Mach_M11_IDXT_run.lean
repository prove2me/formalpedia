-- Prove2me | Theorems.hex_79.hex_c8.Thm_LindbladStructLearn_Mach_M11_IDXT_run
-- name    : LindbladStructLearn.Mach.M11.IDXT_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:47:22.766055+00:00
-- url     : https://prove2.me/theorems/79c89604-5ba8-4cc1-9923-8ccc13aa6636
-- title:
--   Index test of a record runs in $O(k)$ steps
-- statement:
--   The program runs on the log-cost RAM model of the mission: a state $s$ has integer pointer registers $s.\mathrm{ptrs}$, real registers, an integer memory $s.\mathrm{intMem}$ and a real memory $s.\mathrm{mem}$; complex numbers are stored in two consecutive real cells ($\mathrm{rdC}$ reads them). `Exec2 S s s' m` means that the straight-line/loop statement $S$ runs from $s$ to $s'$ in $m$ steps, and `Runs S s Φ m` means it terminates within $m$ steps in a state satisfying $\Phi$. The context `UCtx k n p t s` records the invariant register contents during the update phase: the problem constants $n,k$, the record base pointer $p$, the time $t$, the lookup tables and the integer record memory (`RecMem`).
--
--   Let $j<K$ and let the pointer register $410$ hold the address $\mathrm{recA}(k,p,j)$ of record $j$, with the integer record memory intact. Then the subroutine `IDXT` terminates after
--   $$m\le 8k+12$$
--   steps; it leaves register $430$ equal to $1$ if the record encodes an index pair (`isIdxD`) and $0$ otherwise, register $431$ equal to the support size $D_j(0)$ stored in the record, and changes no memory and only the scratch registers $430,431,465,466,467$.
--
--   This is the test that decides, record by record, whether the coefficient stored there belongs to the unknown vector $x\in\mathbb C^{\mathrm{Idx}(n,k)}$.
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
theorem IDXT_run (k n : ℕ) (hn : 1 ≤ n) (s : MState) (p : ℤ) (j : ℕ) (hj : j < Kc k n)
    (hrec : RecMem n k s.intMem p) (h410 : s.core.ptrs 410 = recA k p j) (h46 : s.core.ptrs 46 = k)
    (h10 : s.core.ptrs 10 = 0) :
    ∃ s' m, Exec2 IDXT s s' m ∧ m ≤ 8 * k + 12 ∧
      s'.core.ptrs 430 = (by classical exact if isIdxD k (Dseq k n j) then 1 else 0) ∧
      s'.core.ptrs 431 = LindbladStructLearn.Mach.A1.recCell k n j 0 ∧
      s'.intMem = s.intMem ∧ s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, q ≠ 430 → q ≠ 431 → q ≠ 465 → q ≠ 466 → q ≠ 467 → s'.core.ptrs q = s.core.ptrs q := by sorry
end LindbladStructLearn.Mach.M11
