-- Prove2me | Theorems.hex_8e.hex_ec.Thm_LindbladStructLearn_Mach_B_UPD13_run
-- name    : LindbladStructLearn.Mach.B.UPD13_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:50:47.039406+00:00
-- url     : https://prove2.me/theorems/8eec8c3d-eb32-46ad-ad49-16ff72c4dbc1
-- title:
--   The update block of Algorithm 5
-- statement:
--   Let $p$ be the record base and $K$ the record count, and suppose $j$, $T$ and the threshold $\tau$ are stored in the designated cells. The update block `UPD13` processes every record $j_r<K$ as follows.
--   1. It forms $y=b-v$, where $b$ is the backup of the current iterate and $v$ the value returned by the last round, separately for the real and imaginary parts.
--   2. It thresholds $y$ at $\tau$, setting $\mathrm{Round}_\tau(y)=0$ if $|y|\le\tau$ and $y$ otherwise.
--   3. It stores the thresholded value as the new backup.
--   4. It writes the thresholded value times the record factor $f$ into the value cells; in the last round ($T\le j+1$) the factor is replaced by $1$.
--
--   It also increments $j$, halves $\tau$, and leaves all other memory, the pointer registers below $300$, the output and the durations unchanged. It terminates within $30+60K$ steps.
--
--   **Formalization Note** This is an auxiliary lemma in the verification of the learner `prog13 k` of Supplement Theorem 5.13, defined in `Definitions.Def_LindbladStructLearn_Learner13`. That learner reuses the session learner `prog55 k` of Theorem 5.5 (`Definitions.Def_LindbladStructLearn_Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`. `DetRun P m s u` means that `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.13 (p.48), Algorithm 5 (p.46), Theorem 5.11 and Lemma 5.12 (pp.47–48): machine-level verification of the learner

import Mathlib
import Definitions.hex_29.hex_b2.Def_LindbladStructLearn_adjTermCoeff
import Definitions.hex_55.hex_39.Def_LindbladStructLearn_adjTermPauli
import Definitions.hex_f9.hex_c1.Def_LindbladStructLearn_Admissible
import Definitions.hex_5e.hex_0a.Def_LindbladStructLearn_alg1Input
import Definitions.hex_3a.hex_46.Def_LindbladStructLearn_Alg1Learner
import Definitions.hex_3b.hex_85.Def_LindbladStructLearn_alg1Sample
import Definitions.hex_e7.hex_6e.Def_LindbladStructLearn_alg2Law
import Definitions.hex_1f.hex_70.Def_LindbladStructLearn_alg2Rounds
import Definitions.hex_50.hex_ab.Def_LindbladStructLearn_alg2Step
import Definitions.hex_a9.hex_2e.Def_LindbladStructLearn_alg2Weight
import Definitions.hex_f8.hex_31.Def_LindbladStructLearn_alg3Law
import Definitions.hex_0b.hex_f5.Def_LindbladStructLearn_alg4Iter
import Definitions.hex_ae.hex_1d.Def_LindbladStructLearn_Amat
import Definitions.hex_83.hex_eb.Def_LindbladStructLearn_ApproxDegLe
import Definitions.hex_d9.hex_a9.Def_LindbladStructLearn_b1Norm
import Definitions.hex_e7.hex_81.Def_LindbladStructLearn_boolChar
import Definitions.hex_ef.hex_de.Def_LindbladStructLearn_bornAmp
import Definitions.hex_28.hex_df.Def_LindbladStructLearn_branches
import Definitions.hex_1d.hex_a7.Def_LindbladStructLearn_chi
import Definitions.hex_77.hex_23.Def_LindbladStructLearn_confuses
import Definitions.hex_b4.hex_01.Def_LindbladStructLearn_coreProgram
import Definitions.hex_22.hex_fb.Def_LindbladStructLearn_decode
import Definitions.hex_dc.hex_46.Def_LindbladStructLearn_decodeLindblad
import Definitions.hex_da.hex_27.Def_LindbladStructLearn_deg
import Definitions.hex_5e.hex_73.Def_LindbladStructLearn_Eell
import Definitions.hex_a4.hex_e8.Def_LindbladStructLearn_eigenProj
import Definitions.hex_1b.hex_53.Def_LindbladStructLearn_Etrunc
import Definitions.hex_89.hex_c1.Def_LindbladStructLearn_expVec
import Definitions.hex_36.hex_da.Def_LindbladStructLearn_ext
import Definitions.hex_a0.hex_67.Def_LindbladStructLearn_FinDist_bind
import Definitions.hex_91.hex_40.Def_LindbladStructLearn_FinDist_expect
import Definitions.hex_40.hex_3c.Def_LindbladStructLearn_FinDist
import Definitions.hex_77.hex_5c.Def_LindbladStructLearn_FinDist_uniform
import Definitions.hex_f9.hex_d0.Def_LindbladStructLearn_Fvec
import Definitions.hex_c2.hex_c9.Def_LindbladStructLearn_goalInput
import Definitions.hex_ef.hex_86.Def_LindbladStructLearn_Halted
import Definitions.hex_45.hex_10.Def_LindbladStructLearn_Idx
import Definitions.hex_7b.hex_00.Def_LindbladStructLearn_initState
import Definitions.hex_7e.hex_6c.Def_LindbladStructLearn_Instr
import Definitions.hex_d5.hex_51.Def_LindbladStructLearn_IsChannel
import Definitions.hex_7e.hex_ca.Def_LindbladStructLearn_IsKLocal
import Definitions.hex_68.hex_1d.Def_LindbladStructLearn_IsLindbladParams
import Definitions.hex_2a.hex_67.Def_LindbladStructLearn_letterMul
import Definitions.hex_1a.hex_35.Def_LindbladStructLearn_letterPhase
import Definitions.hex_a5.hex_7b.Def_LindbladStructLearn_lindbladAdj
import Definitions.hex_de.hex_0e.Def_LindbladStructLearn_lindbladSuper
import Definitions.hex_32.hex_65.Def_LindbladStructLearn_locFourier
import Definitions.hex_54.hex_e8.Def_LindbladStructLearn_mass
import Definitions.hex_3c.hex_7d.Def_LindbladStructLearn_MState
import Definitions.hex_17.hex_f1.Def_LindbladStructLearn_ntr
import Definitions.hex_54.hex_11.Def_LindbladStructLearn_oneEigenProj
import Definitions.hex_7c.hex_c8.Def_LindbladStructLearn_pairSupport
import Definitions.hex_ac.hex_97.Def_LindbladStructLearn_pauliAvg
import Definitions.hex_0c.hex_e0.Def_LindbladStructLearn_pauliPhase
import Definitions.hex_b8.hex_b3.Def_LindbladStructLearn_pauliProd
import Definitions.hex_59.hex_91.Def_LindbladStructLearn_paulisOn
import Definitions.hex_6f.hex_b4.Def_LindbladStructLearn_Program
import Definitions.hex_05.hex_2b.Def_LindbladStructLearn_Reach
import Definitions.hex_53.hex_79.Def_LindbladStructLearn_recordPair
import Definitions.hex_6a.hex_c6.Def_LindbladStructLearn_restrict
import Definitions.hex_52.hex_3c.Def_LindbladStructLearn_roundVec
import Definitions.hex_2d.hex_da.Def_LindbladStructLearn_Supplement_HamiltonianF
import Definitions.hex_a0.hex_9c.Def_LindbladStructLearn_Supplement_HamiltonianModel
import Definitions.hex_e2.hex_13.Def_LindbladStructLearn_Supplement_Learner
import Definitions.hex_ec.hex_cc.Def_LindbladStructLearn_Supplement_Session
import Definitions.hex_66.hex_9e.Def_LindbladStructLearn_toIdx
import Definitions.hex_0b.hex_93.Def_LindbladStructLearn_Vmat
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model
import Definitions.hex_3e.hex_e8.Def_LindbladTolerant_Testing_matrix_model
import Definitions.hex_49.hex_66.Def_LindbladTolerant_Testing_protocols
import Definitions.hex_fd.hex_07.Def_LindbladTolerant_Testing_quantum_instruments
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem UPD13_run (k K : ℕ) (x : MState) (p : ℤ) (h12 : x.core.ptrs 12 = p) (hp : 36 ≤ p)
    (h14 : x.core.ptrs 14 = K) (h18 : x.core.ptrs 18 = 3 * k + 3) (j T : ℤ) (τ : ℝ)
    (hj : x.intMem (-1) = j) (hT : x.intMem 1 = T) (hτ : x.core.mem (-1) = τ) :
    Runs UPD13 x (fun u =>
      u.intMem = Function.update x.intMem (-1) (j + 1) ∧ u.output = x.output ∧ u.durations = x.durations ∧
      (∀ q, q < 300 → u.core.ptrs q = x.core.ptrs q) ∧
      u.core.ptrs 309 = j + 1 ∧ u.core.ptrs 310 = T ∧
      u.core.mem (-1) = τ * (1 / 2) ∧
      (∀ jr < K,
        let a := x.core.mem (bkA jr - 1) - x.core.mem (recA k p jr + 3 * k + 1)
        let b := x.core.mem (bkA jr - 2) - x.core.mem (recA k p jr + 3 * k + 2)
        let f := if T ≤ j + 1 then 1 else x.core.mem (bkA jr)
        u.core.mem (bkA jr) = x.core.mem (bkA jr) ∧
        u.core.mem (bkA jr - 1) = thrRe τ a b ∧ u.core.mem (bkA jr - 2) = thrIm τ a b ∧
        u.core.mem (recA k p jr + 3 * k + 1) = thrRe τ a b * f ∧
        u.core.mem (recA k p jr + 3 * k + 2) = thrIm τ a b * f) ∧
      (∀ z, z ≠ -1 → (∀ jr < K, z ≠ bkA jr ∧ z ≠ bkA jr - 1 ∧ z ≠ bkA jr - 2 ∧
          z ≠ recA k p jr + 3 * k + 1 ∧ z ≠ recA k p jr + 3 * k + 2) → u.core.mem z = x.core.mem z))
      (updCost K) := by sorry
end LindbladStructLearn.Mach.B
