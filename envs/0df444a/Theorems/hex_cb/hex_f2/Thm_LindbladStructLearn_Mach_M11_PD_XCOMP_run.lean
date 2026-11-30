-- Prove2me | Theorems.hex_cb.hex_f2.Thm_LindbladStructLearn_Mach_M11_PD_XCOMP_run
-- name    : LindbladStructLearn.Mach.M11.PD.XCOMP_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:50:49.275324+00:00
-- url     : https://prove2.me/theorems/cbf2a7a2-5d00-4881-b090-b784d40bfd99
-- title:
--   The extra column entry of one index record
-- statement:
--   The program runs on the log-cost RAM model of the mission: a state $s$ has integer pointer registers $s.\mathrm{ptrs}$, real registers, an integer memory $s.\mathrm{intMem}$ and a real memory $s.\mathrm{mem}$; complex numbers are stored in two consecutive real cells ($\mathrm{rdC}$ reads them). `Exec2 S s s' m` means that the straight-line/loop statement $S$ runs from $s$ to $s'$ in $m$ steps, and `Runs S s Φ m` means it terminates within $m$ steps in a state satisfying $\Phi$. The context `UCtx k n p t s` records the invariant register contents during the update phase: the problem constants $n,k$, the record base pointer $p$, the time $t$, the lookup tables and the integer record memory (`RecMem`).
--
--   Assume `UCtx k n p t y_0`, let $b<K$ be an index record and let registers $410,431$ hold $\mathrm{recA}(k,p,b)$ and $D_b(0)$. Then `XCOMP k` terminates within $100k+100$ steps; it adds to the accumulator the single pair
--   $$\big(\mathrm{oN}(x_{D_b}),\ \overline{\,i^{\,\mathrm{EX}(D_b)}\,}\big),$$
--   i.e. the entry of the matrix $V$ that links the index pair $Q_b$ to the pair obtained by multiplying $P_1$ and $P_2$ letter by letter, and touches only the scratch frame `FrM`.
--
--   This is the "extra" term of each column of $V$ in the third update pass.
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

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
theorem XCOMP_run {k : ℕ} {n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {p : ℤ} {t : ℝ} (y0 : MState) (hU : UCtx k n p t y0)
    (b : ℕ) (hb : b < Rec.Kc k n) (hidx : isIdxD k (Rec.Dseq k n b))
    (h410 : y0.core.ptrs 410 = recA k p b) (h431 : y0.core.ptrs 431 = Rec.Dseq k n b 0) :
    Runs (XCOMP k) y0 (fun y => WAcc k n p ⟨y0.core.regs 541, y0.core.regs 542⟩ y0 y
      [(oN k n (xDv k (Rec.Dseq k n b)),
        star (Complex.I ^ EX k (Rec.Dseq k n b) (Rec.Dseq k n b 0)))] ∧ FrM k y0 y) (100 * k + 100) := by sorry
end LindbladStructLearn.Mach.M11.PD
