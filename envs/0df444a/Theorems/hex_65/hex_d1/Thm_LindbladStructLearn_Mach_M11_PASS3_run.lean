-- Prove2me | Theorems.hex_65.hex_d1.Thm_LindbladStructLearn_Mach_M11_PASS3_run
-- name    : LindbladStructLearn.Mach.M11.PASS3_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:50:31.899146+00:00
-- url     : https://prove2.me/theorems/65d1bc4f-e622-4e14-8a7b-7ea50abf0a24
-- title:
--   Third update pass: applying the change-of-basis matrix
-- statement:
--   The program runs on the log-cost RAM model of the mission: a state $s$ has integer pointer registers $s.\mathrm{ptrs}$, real registers, an integer memory $s.\mathrm{intMem}$ and a real memory $s.\mathrm{mem}$; complex numbers are stored in two consecutive real cells ($\mathrm{rdC}$ reads them). `Exec2 S s s' m` means that the straight-line/loop statement $S$ runs from $s$ to $s'$ in $m$ steps, and `Runs S s Φ m` means it terminates within $m$ steps in a state satisfying $\Phi$. The context `UCtx k n p t s` records the invariant register contents during the update phase: the problem constants $n,k$, the record base pointer $p$, the time $t$, the lookup tables and the integer record memory (`RecMem`).
--
--   Assume `UCtx k n p t s` and that the accumulator cells $\mathrm{sc}(j)+4$ are $0$ for all $j<K$. Then `PASS3 k` terminates within $c_{P3}(k)(K+1)$ steps, preserves the context, and for every $j<K$ leaves in $\mathrm{sc}(j)+4$ the value
--   $$W_j=\mathrm{Wspec}(Z)_j=\sum_{b<K,\ b\ \text{index}}\ \sum_{(j',c)\in \mathrm{pushAll}(D_b),\,j'=j} c\,Z_b ,$$
--   where $Z_b$ is the content of $\mathrm{sc}(b)+2$ and $\mathrm{pushAll}(D_b)$ lists the nonzero entries of column $b$ of the matrix $V$ (the inverse of the transfer matrix $A$ restricted to index pairs). Only the accumulator cells and scratch zones are written.
--
--   Together with `Wspec_eq` this shows the machine computes $V\,Z=A^{-1}Z$, the linear-algebra step $x\mapsto x-A^{-1}\mathrm{round}_\tau(\widehat F)$ of Algorithm 4.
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
open LindbladStructLearn.Mach.M11.PD
open Classical in
theorem PASS3_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t : ℝ) (s : MState) (hU : UCtx k n p t s)
    (hW0 : ∀ j < Kc k n, rdC s (scC k n p j + 4) = 0) :
    ∃ s' m, Exec2 (PASS3 k) s s' m ∧ m ≤ cP3 k * (Kc k n + 1) ∧ UCtx k n p t s' ∧
      (∀ j < Kc k n, rdC s' (scC k n p j + 4) = Wspec k n (fun b => rdC s (scC k n p b + 2)) j) ∧
      (∀ w, (∀ j < Kc k n, w ≠ scC k n p j + 4 ∧ w ≠ scC k n p j + 5) → s'.core.mem w = s.core.mem w) ∧
      (∀ w, ¬ InZones k w → s'.intMem w = s.intMem w) ∧
      (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q) := by sorry
end LindbladStructLearn.Mach.M11
