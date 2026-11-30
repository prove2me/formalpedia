-- Prove2me | Theorems.hex_74.hex_4a.Thm_LindbladStructLearn_Mach_B_round_step13
-- name    : LindbladStructLearn.Mach.B.round_step13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:51:36.041203+00:00
-- url     : https://prove2.me/theorems/744a735f-f6a6-42b3-9074-43fe675f6893
-- title:
--   One round of the session learner inside a larger program
-- statement:
--   Let $P$ be any program that contains the round code of the Theorem 5.5 learner at its standard addresses and halts at address $a_J$ (`RoundPlaced13`). Let $V$ be a running configuration at the round start $a_R$ that satisfies the record-table invariant `CInv`, and whose record value cells hold the query vector $\mathrm{ext}(x)$, $x\in\mathbb C^{\mathcal I}$. Then running $P$ for $N\ge C_r$ steps is a uniform average over $G$ coin strings $b$:
--
--   $$
--   \mathbb E_N[f](V)=\sum_{b\in\{0,1\}^G}2^{-G}f(U_b),
--   $$
--
--   and the end configurations $U_b$ have the following properties.
--   1. Each $U_b$ has halted with output pointer unchanged and program counter $a_J+1$.
--   2. Each $U_b$ keeps the invariant, the durations and the stored phase-I estimates $\hat E$.
--   3. The work of each $U_b$ is at most the work of $V$ plus $C\le C_r$.
--   4. The memory below the output pointer and the integer memory of the records are unchanged.
--
--   Moreover, suppose $0\le\varepsilon\le12$ and $\tfrac83\cdot\tfrac87\cdot2\|\mathrm{ext}(x)\|_{B1}\,k\,t\le\tfrac34$. Then there is a bad event of probability at most $K\cdot4e^{-\varepsilon^2m/48}$ outside which every coordinate $a$ satisfies
--
--   $$
--   \big\|\mathrm{decode}(U_b)_a\,t-(E_t(x)_a-\hat E_a)\big\|\le2\varepsilon+4(3/4)^{\Gamma+1}.
--   $$
--
--   Here $E_t(x)=$ `expVec t x`.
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Supplement (wexp)
open Classical in
theorem round_step13 {n : ℕ} {k : ℕ} {P : Program} (RP : RoundPlaced13 P k) {evo : ℝ → Super (Qubits n) (Qubits n)}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (x : Idx n k → ℂ) (Prm : RParams) (h : 0 < Prm.teta)
    (hd : 0 < Prm.delta) (hm : 0 < Prm.m) (ht : 0 < Prm.t) (V : MState) (hpc : V.core.pc = aR)
    (hout : V.output = none) (hC : CInv n k Prm V)
    (fval : ∀ j < Kc k n, validD k (Dseq k n j) →
      V.core.mem (recA k (V.core.ptrs 12) j + 3 * k + 1) = (ext x (pairOf n k (Dseq k n j))).re ∧
      V.core.mem (recA k (V.core.ptrs 12) j + 3 * k + 2) = (ext x (pairOf n k (Dseq k n j))).im)
    (N Cr : ℕ) (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) → roundCost n k Prm h v0 ≤ Cr) (hCr : Cr ≤ N)
    (f : MState → ℝ≥0∞) :
    ∃ (G : ℕ) (U : (Fin G → Fin 2) → MState) (C : ℕ),
      wexp P n evo N V f = ∑ b : Fin G → Fin 2, (1 / 2) ^ G * f (U b) ∧ C ≤ Cr ∧
      (∀ b, CInv n k Prm (U b) ∧ (U b).output = some (V.core.ptrs 12) ∧ (U b).core.pc = aJ k + 1 ∧
        (U b).core.ptrs 12 = V.core.ptrs 12 ∧
        (U b).durations = V.durations ∧ (U b).work ≤ V.work + C ∧
        (∀ jr < Kc k n, Ehat k (U b) jr = Ehat k V jr) ∧
        (∀ w, w ≤ V.core.ptrs 12 → (U b).core.mem w = V.core.mem w) ∧
        (∀ w, w < recA k (V.core.ptrs 12) (Kc k n) → (U b).intMem w = V.intMem w)) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 12 → 8 / 3 * (8 / 7 * (2 * b1Norm (ext x))) * k * Prm.t ≤ 3 / 4 →
        ∃ Bad : (Fin G → Fin 2) → Prop,
          ∑ b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G * (if Bad b then (1 : ℝ) else 0) ≤
            Kc k n * (4 * Real.exp (-(ε ^ 2 * Prm.m / 48))) ∧
          ∀ b, ¬ Bad b → ∀ a : Idx n k, ∃ jr < Kc k n, validD k (Dseq k n jr) ∧ pairOf n k (Dseq k n jr) = a.1 ∧
            ‖decode n k (U b) a.1 * Prm.t - (expVec Prm.t x a - Ehat k V jr)‖ ≤
              2 * ε + 4 * (3 / 4) ^ (Prm.Gam h + 1) := by sorry
end LindbladStructLearn.Mach.B
