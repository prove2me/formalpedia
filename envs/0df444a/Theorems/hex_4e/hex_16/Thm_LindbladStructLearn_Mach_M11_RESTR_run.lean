-- Prove2me | Theorems.hex_4e.hex_16.Thm_LindbladStructLearn_Mach_M11_RESTR_run
-- name    : LindbladStructLearn.Mach.M11.RESTR_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:47:52.555542+00:00
-- url     : https://prove2.me/theorems/4e162884-5341-4243-ac52-4249508caff8
-- title:
--   Restriction of a record to a sub-support runs in $O(k)$ steps
-- statement:
--   The program runs on the log-cost RAM model of the mission: a state $s$ has integer pointer registers $s.\mathrm{ptrs}$, real registers, an integer memory $s.\mathrm{intMem}$ and a real memory $s.\mathrm{mem}$; complex numbers are stored in two consecutive real cells ($\mathrm{rdC}$ reads them). `Exec2 S s s' m` means that the straight-line/loop statement $S$ runs from $s$ to $s'$ in $m$ steps, and `Runs S s Φ m` means it terminates within $m$ steps in a state satisfying $\Phi$. The context `UCtx k n p t s` records the invariant register contents during the update phase: the problem constants $n,k$, the record base pointer $p$, the time $t$, the lookup tables and the integer record memory (`RecMem`).
--
--   Let $j<K$ with $D_j$ valid, and suppose the integer cells $\mathrm{zb}(k,z)-r$ ($r<D_j(0)$, $z\in\{1,2\}$) hold the binary digits of a mask $u$. Then `RESTR k z` terminates after at most $30k+30$ steps and writes the digit vector of the restricted pair $Q_j|_{u}$ (`restrD k D_j u`) into the cells $\mathrm{zb}(k,0)-i$, $i\le 3k$; registers $435,436,437$ hold its support size and the flags "the restricted $P_1$ is the identity" and "the restricted $P_2$ is the identity". All other integer cells, the real memory and the registers outside the scratch range are unchanged.
--
--   Restrictions $Q|_U$ to subsets $U$ of the support are the basic operation of the rooted Ursell transform.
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
theorem RESTR_run (k n z : ℕ) (hn : 1 ≤ n) (hz : z = 1 ∨ z = 2) (s : MState) (p : ℤ) (hp : 0 ≤ p) (j : ℕ) (hj : j < Kc k n)
    (hv : validD k (Dseq k n j)) (hrec : RecMem n k s.intMem p) (h410 : s.core.ptrs 410 = recA k p j)
    (h431 : s.core.ptrs 431 = Dseq k n j 0) (h46 : s.core.ptrs 46 = k) (h10 : s.core.ptrs 10 = 0) (u : ℕ)
    (hb : ∀ r < Dseq k n j 0, s.intMem (zb k z - r) = bit u r) :
    ∃ s' m, Exec2 (RESTR k z) s s' m ∧ m ≤ 30 * k + 30 ∧
      (∀ i ≤ 3 * k, s'.intMem (zb k 0 - i) = restrD k (Dseq k n j) u i) ∧
      s'.core.ptrs 435 = restrD k (Dseq k n j) u 0 ∧
      s'.core.ptrs 436 = (if l1Z k (restrD k (Dseq k n j) u) then 1 else 0) ∧
      s'.core.ptrs 437 = (if l2Z k (restrD k (Dseq k n j) u) then 1 else 0) ∧
      (∀ w, (∀ i ≤ 3 * k, w ≠ zb k 0 - i) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, (q < 435 ∨ (437 < q ∧ q < 453) ∨ 464 < q) → s'.core.ptrs q = s.core.ptrs q := by sorry
end LindbladStructLearn.Mach.M11
