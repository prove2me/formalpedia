-- Prove2me | Theorems.hex_57.hex_fc.Thm_LindbladStructLearn_Mach_M11_reach_zero11
-- name    : LindbladStructLearn.Mach.M11.reach_zero11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:54:49.748023+00:00
-- url     : https://prove2.me/theorems/57fc6c59-ece9-4083-b4f6-7cf0cf3d6001
-- title:
--   Theorem 1.1, the trivial case $g\le\varepsilon$ or $d=0$
-- statement:
--   If $g\le\varepsilon$ or $d=0$, the program `prog11 k` on input $(n,d,g,\varepsilon,\delta)$ behaves deterministically: there is a single state $z$ such that, for any oracle evolution and any budget $N\ge14$, every reachable state equals $z$; the state $z$ is halted, used at most $14$ units of work, performed no experiment ($z.\mathrm{durations}=[\,]$), and outputs the zero Lindbladian $\widehat\lambda=0$. Consequently the output distribution is the point mass at $z$.
--
--   In this case the zero output is already $\varepsilon$-accurate (because $\|\lambda\|_{B1}\le g\le\varepsilon$, or because degree $0$ forces $\|\lambda\|_{B1}<\varepsilon/(100\cdot16^k)$), so Theorem 1.1 holds trivially.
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
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
open Classical in
theorem reach_zero11 {n : ℕ} {k : ℕ} (d : ℕ) (g ε δ : ℝ) (hz : g ≤ ε ∨ d = 0) :
    ∃ z, (∀ (evo : ℝ → Super (Qubits n) (Qubits n)) N s, 14 ≤ N →
        Reach (prog11 k) n evo N (goalInput n d g ε δ) s → s = z) ∧
      Halted z ∧ z.work ≤ 14 ∧ z.durations = [] ∧ (∀ P, decodeLindblad n k z P = 0) ∧
      ∀ (evo : ℝ → Super (Qubits n) (Qubits n)) N, 14 ≤ N → ∀ E : MState → Prop,
        mass (prog11 k) n evo N (goalInput n d g ε δ) E = if E z then 1 else 0 := by sorry
end LindbladStructLearn.Mach.M11
