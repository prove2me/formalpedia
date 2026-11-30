-- Prove2me | Theorems.hex_73.hex_f5.Thm_LindbladStructLearn_Mach_M11_post_round11
-- name    : LindbladStructLearn.Mach.M11.post_round11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:52:18.032998+00:00
-- url     : https://prove2.me/theorems/73f5e50f-9f60-5d0d-b9d8-833fe8530c52
-- title:
--   After one round the loop invariant advances or the machine halts with the estimate
-- statement:
--   The program runs on the log-cost RAM model of the mission: a state $s$ has integer pointer registers $s.\mathrm{ptrs}$, real registers, an integer memory $s.\mathrm{intMem}$ and a real memory $s.\mathrm{mem}$; complex numbers are stored in two consecutive real cells ($\mathrm{rdC}$ reads them). `Exec2 S s s' m` means that the straight-line/loop statement $S$ runs from $s$ to $s'$ in $m$ steps, and `Runs S s Φ m` means it terminates within $m$ steps in a state satisfying $\Phi$. The context `UCtx k n p t s` records the invariant register contents during the update phase: the problem constants $n,k$, the record base pointer $p$, the time $t$, the lookup tables and the integer record memory (`RecMem`).
--
--   Let $P$ be a program in which the update block, the loop test and the halting instruction are placed as in `prog11` (`Prog11Placed`). Suppose that at round $j<T$ the state $V$ satisfies the loop invariant `DInv11` with current estimate $x$ (the estimate is stored in the records, the precisions are $g/(2^j\cdot800\cdot16^kd)$ and $g/(2^j\cdot4d)$, the Phase I data equal $\ell$, the durations are $D_0$), and that $U$ is the state after the Phase-II measurements of this round (`RFacts`), with measured data $\mathrm{ex}_a=t\,\mathrm{decode}(U)_a+\ell_a$. Then the machine runs from $U$ for at most $\mathrm{updCost11}(k,K)+2$ steps to a state $u$ such that either
--
--   1. $j+1<T$ and $u$ satisfies `DInv11` at round $j+1$ with estimate $\mathrm{step}_{11}(x)=\mathrm{round}_{\rho_j}\big(x-A^{-1}\mathrm{round}_{\tau_j}\widehat F_K(t,\mathrm{ex},\ell)\big)$, or
--   2. $j+1=T$, the machine has halted at $a_{F}$ with no output and durations $D_0$, and the decoded Lindbladian of the halted state is $\mathrm{ext}(\mathrm{step}_{11}(x))$.
--
--   This is the inductive step of the correctness proof of the refinement loop.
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
open LindbladStructLearn.Rec LindbladStructLearn.Mach.S13
theorem post_round11 {n : ℕ} {k : ℕ} {P : Program} (hP : Prog11Placed P k) (hn : 1 ≤ n) (hk : 1 ≤ k) (Prm : RParams)
    (g : ℝ) (d : ℕ) (el : Idx n k → ℂ) (D0 : List ℝ) (T : ℕ) (hT : Prm.T = T) (j : ℕ) (hj : j < T) (hg0 : 0 ≤ g)
    (x : Idx n k → ℂ) (V : MState) (hD : DInv11 hn Prm g d el D0 j x V) (U : MState)
    (hU : RFacts (n := n) (k := k) Prm V U)
    (ex : Idx n k → ℂ) (hex : ex = fun a => (Prm.t : ℂ) * decode n k U a.1 + el a) :
    ∃ m u, DetRun P m (resume (aU11 k) U) u ∧ m ≤ updCost11 k (Kc k n) + 2 ∧
      ((j + 1 < T ∧ DInv11 hn Prm g d el D0 (j + 1) (step11 k g d j Prm.t ex el x) u) ∨
       (j + 1 = T ∧ u.core.pc = aF11 k ∧ u.output = none ∧ u.durations = D0 ∧
        ∀ Q, decodeLindblad n k (haltSt u 12) Q = ext (step11 k g d j Prm.t ex el x) Q)) := by sorry
end LindbladStructLearn.Mach.M11
