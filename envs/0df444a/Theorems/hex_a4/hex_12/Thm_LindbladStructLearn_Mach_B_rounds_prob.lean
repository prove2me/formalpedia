-- Prove2me | Theorems.hex_a4.hex_12.Thm_LindbladStructLearn_Mach_B_rounds_prob
-- name    : LindbladStructLearn.Mach.B.rounds_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:51:02.403264+00:00
-- url     : https://prove2.me/theorems/a4123192-baf3-45a8-ba08-5d84154afdcb
-- title:
--   Success probability of the remaining rounds
-- statement:
--   Fix the parameters of Theorem 5.13 in the main branch: $t=1/(400kg)$, $\eta=\varepsilon/20$ and $T=\lceil\log_2(1/\varepsilon)\rceil$. Let $q=K\cdot4e^{-(3t\eta/8)^2m/48}$ be the per-round failure bound. Let $j+r=T$ with $r\ge1$, and suppose the estimates so far were $\varepsilon/20$-accurate at the iterates. Then from any configuration $V$ satisfying the round-$j$ invariant with iterate $x^{(j)}$ and phase-I accuracy $t\eta/8$,
--
--   $$
--   1-r\,q\;\le\;\mathbb E_{r\,B_r}\big[\mathbf 1\{\text{halted and }\|\mathrm{decode}-\lambda\|_\infty\le\varepsilon\}\big](V),
--   $$
--
--   where $B_r$ is the per-round step budget.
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
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
open Classical in
theorem rounds_prob {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (lam : HIdx n k → ℂ) (hB1 : b1Norm (hamVec lam) ≤ g)
    (hinf : ∀ P, ‖lam P‖ ≤ 1) (t η : ℝ) (htdef : t = 1 / (400 * k) / g) (hηdef : η = ε * (1 / 20))
    (h : 0 < (prmOf k n (T13 ε) t η δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) → roundCost n k (prmOf k n (T13 ε) t η δ) h v0 ≤ Cr)
    (D0 : List ℝ) (evo : ℝ → Super (Qubits n) (Qubits n)) :
    ∀ r j, j + r = T13 ε → 1 ≤ r → ∀ (Fh : ℕ → (HIdx n k → ℂ) → (HIdx n k → ℂ)),
      (∀ i < j, ‖rtF t lam (alg5Iter Fh i) - Fh i (alg5Iter Fh i)‖ ≤ ε / 20) →
      ∀ V, DInv hn d0 (prmOf k n (T13 ε) t η δ) (t * η / 8) (expVec t (toIdx (hv2 lam))) D0 j
        (alg5Iter Fh j) V →
      ENNReal.ofReal (1 - r * (Kc k n * (4 * Real.exp (-((3 * (t * η) / 8) ^ 2 *
          (prmOf k n (T13 ε) t η δ).m / 48))))) ≤
        wexp (prog13 k) n evo (r * Br13 k n Cr) V (ffin13 n k lam ε) := by sorry
end LindbladStructLearn.Mach.B
