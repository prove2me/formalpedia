-- Prove2me | Theorems.hex_b4.hex_3d.Thm_LindbladStructLearn_Mach_B_blockE_run
-- name    : LindbladStructLearn.Mach.B.blockE_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:14:01.346229+00:00
-- url     : https://prove2.me/theorems/b43d4d14-c7c5-442b-93ed-05326ba0b23b
-- title:
--   One sampling block adds its value
-- statement:
--   Running one sampling block for coordinate $P$ adds $f\cdot c_\ell\cdot\overline{\mathrm{tr}}(\sigma_{Q_\ell}\sigma_R)$ to the accumulator registers. Here $(c_\ell,Q_\ell,\cdot)$ is the path of length $\ell$ from the start state $\mathrm{st}_0(P,\rho)$ driven by the decoded letters of the block, and $R$ is $\rho$ restricted to the support of $P$. The work arrays are clean again afterwards, and the block pointer advances by the block size.
--
--   **Formalization Note** This is an auxiliary verification lemma for the learner `prog55 k` of Theorem 5.5, defined in `Definitions.Def_LindbladStructLearn_Learner55`. States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st` executes from `s` in at most `c` steps and ends in a state satisfying `Q`.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.5 (p.40): machine-level verification of the learner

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

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
theorem blockE_run {n : ℕ} {k : ℕ} (D : U.Tables n k) (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (cap : ℕ)
    (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ)
    (P : Pauli n × Pauli n) (hP1 : P.1 ≠ 0) (hPk : (pairSupport P).card ≤ k) (ρ : Pauli n) (y : MState)
    (rec blk st0' bp0 : ℤ) (ℓ : ℕ) (f : ℝ) (siteP : ℕ → Fin n) (bits : ℤ → ℤ)
    (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y) (hfr : ∀ z, ROr A72 A133 n cap z → y.intMem z = M0 z)
    (hT : TabsAt D x M0 y.core.mem NC LB BPJ CB (ROr A72 A133 n cap))
    (hclean : ∀ i : Fin n, y.intMem (A72 + (i : ℕ)) = 0 ∧ y.intMem (A72 + n + (i : ℕ)) = 0)
    (hrec : RecSites k M0 rec P siteP) (hrecRO : ∀ i : ℕ, i ≤ 3 * k + 2 → ROr A72 A133 n cap (rec + i))
    (h0 : y.core.ptrs 0 = n) (h160 : y.core.ptrs 160 = rec) (h163 : y.core.ptrs 163 = blk)
    (h169 : y.core.ptrs 169 = (pairSupport P).card) (h156 : y.core.ptrs 156 = st0')
    (hℓ : M0 blk = ℓ) (hf : y.core.mem blk = f) (hρ : ∀ j : Fin n, M0 (blk + 1 + (j : ℕ)) = ((ρ j : ℕ) : ℤ))
    (hbRO : ∀ i : ℕ, i < bsz n k BG BG' ℓ → ROr A72 A133 n cap (blk + i))
    (hsteps : ∀ s < ℓ, StepAt M0 bits BG BG' (blk + 1 + n + memOff k BG BG' s) (bp0 + bitOff k BG BG' s) (bsv k s))
    (hST : ∀ s < ℓ, M0 (st0' + 2 * s) = bsv k s ∧ ROr A72 A133 n cap (st0' + 2 * s))
    (hOK : U.TabOK D) (hBG : D.BG = BG) (hBG' : D.BG' = BG') (hbs : ∀ s, D.bs s = bsv k s)
    (hA72 : 36 ≤ A72) (hA : A72 + 2 * n ≤ A133) (hcap : k + k * ℓ ≤ cap) :
    let σℓ := pathF x D 0 (omBlk k BG BG' bits bp0) ℓ (U.st0 P ρ)
    Runs blockE y (BlockOut n y M0 A72 A133 cap
      ((f : ℂ) * (σℓ.1 * ntr (pauliMatrix σℓ.2.1 * pauliMatrix (restrict (pairSupport P) ρ))))
      (blk + bsz n k BG BG' ℓ)) (blkCost k ℓ) := by sorry
end LindbladStructLearn.Mach.B
