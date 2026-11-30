-- Prove2me | Theorems.hex_7c.hex_2a.Thm_LindbladStructLearn_Mach_B_recE_run
-- name    : LindbladStructLearn.Mach.B.recE_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:14:20.274549+00:00
-- url     : https://prove2.me/theorems/7c2a08c2-a65c-4b70-a80f-4dfe75a2675f
-- title:
--   Estimate of one record
-- statement:
--   For an index record with pair $P$, the record body writes the real and imaginary parts of $V=\sum_g\mathrm{blkVal}(P,\text{block }g)$ to the record's real cells. Records that are not index records are skipped.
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
theorem recE_run {n : ℕ} {k : ℕ} (D : U.Tables n k) (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (cap : ℕ)
    (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ)
    (P : Pauli n × Pauli n) (y : MState) (rec st0' : ℤ) (siteP : ℕ → Fin n) (bits : ℤ → ℤ)
    (T : ℕ) (addr : ℕ → ℤ) (ℓs : ℕ → ℕ) (fs : ℕ → ℝ) (ρs : ℕ → Pauli n) (bps : ℕ → ℤ) (fl : ℤ)
    (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y) (hfr : ∀ z, ROr A72 A133 n cap z → y.intMem z = M0 z)
    (hT : TabsAt D x M0 y.core.mem NC LB BPJ CB (ROr A72 A133 n cap))
    (hclean : ∀ i : Fin n, y.intMem (A72 + (i : ℕ)) = 0 ∧ y.intMem (A72 + n + (i : ℕ)) = 0)
    (hfl : y.intMem (y.core.ptrs 161) = fl)
    (hP : 0 < fl → P.1 ≠ 0 ∧ (pairSupport P).card ≤ k ∧ RecSites k M0 rec P siteP)
    (hrecRO : ∀ i : ℕ, i ≤ 3 * k + 2 → ROr A72 A133 n cap (rec + i))
    (h0 : y.core.ptrs 0 = n) (h160 : y.core.ptrs 160 = rec) (h159 : y.core.ptrs 159 = addr 0)
    (h156 : y.core.ptrs 156 = st0') (h121 : y.core.ptrs 121 = addr T)
    (hblk : ∀ g < T, BlkOK n k M0 y.core.mem cap A72 A133 BG BG' st0' bits (addr g) (ℓs g) (fs g) (ρs g) (bps g))
    (haddr : ∀ g < T, addr (g + 1) = addr g + bsz n k BG BG' (ℓs g))
    (hOK : U.TabOK D) (hBG : D.BG = BG) (hBG' : D.BG' = BG') (hbs : ∀ s, D.bs s = bsv k s)
    (hA72 : 36 ≤ A72) (hA : A72 + 2 * n ≤ A133) :
    Runs recE y (RecOut n k y M0 A72 A133 cap fl rec
      (∑ g ∈ Finset.range T, blkVal x D BG BG' bits P (ℓs g) (fs g) (ρs g) (bps g))) (recCost k T ℓs) := by sorry
end LindbladStructLearn.Mach.B
