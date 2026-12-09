-- Prove2me | Theorems.hex_aa.hex_b1.Thm_HKOT23_rounded_batch_signed_word_program
-- name    : HKOT23.rounded_batch_signed_word_program
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:56:48.198521+00:00
-- url     : https://prove2.me/theorems/aab1baa8-5654-5592-ad62-239f428070cd
-- title:
--   Bounded signed-word program for the rounded HKOT estimator
-- statement:
--   Given the rational seeded basis-walk representation, an input-independent signed integer straight-line program computes fixed-point numerators for a maximum-norm column of a suitable power of the Hermitian rounded sample estimator. The word initialization encodes selected input bits by sign flags. The trace is safe on every transcript, obeys the required polynomial length and polylogarithmic word width, and writes the shifted numerators for offset-binary readout. The reference operator and its concentration event agree with the rounded matrix estimator.
-- source:
--   Haah et al., https://arxiv.org/abs/2302.14066, Appendix C (finite-arithmetic implementation)

import Mathlib
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_dc.hex_3b.Def_QAlgorithms_Defs_SchurUnitaryEnsembles
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option linter.all false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator
open Section5Verified.HermiteArithmetic

open Classical in
theorem HKOT23.rounded_batch_signed_word_program
    (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ C ≤ C' ∧ ∃ k' : ℕ, k ≤ k' ∧
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∀ (m : ℕ) (P : PureTomography b m) (h : ℕ)
        (seed : Qubits P.seedBits ≃ (Fin m → Qubits h))
        (V : Qubits h → Matrix.unitaryGroup (Fin (2^b)) ℂ)
        (L h₀ : ℕ) (loc : Fin m → Fin L → Fin h₀ ↪ Fin P.seedBits)
        (num : Qubits h₀ → Section5IntegerMatrix (2^b)),
        (m : ℝ) ≤ C*(2:ℝ)^b/τ →
        (∃ hbatch : ℕ, m = 2^hbatch) →
        (L:ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ)) →
        (2:ℝ)^h₀ ≤ C*(b+1)^k →
        (∀ w, (num w).Bounded 5) →
        (∀ r j, (V (seed r j)).val = ((5:ℂ)^L)⁻¹ •
          ((List.ofFn (fun t : Fin L => num (r ∘ loc j t))).foldl
            (fun A B => B.mul A) (Section5IntegerMatrix.one (2^b))).toRational.toComplex) →
        ∃ (rword fractionalBits : ℕ)
          (inputs : ℕ → Option (Fin (P.seedBits+m*b))) (code : List Instruction)
          (reReg imReg : Qubits b → ℕ) (reValue imValue : Qubits (P.seedBits+m*b) → Qubits b → ℤ),
          3 ≤ rword ∧
          ((3*(3+64*(rword*2+1)^2*code.length)+2*((2^b*2)*(rword*2)) : ℕ):ℝ)
            ≤ C'*((2:ℝ)^b/τ)^k' ∧
          (rword*2 : ℝ)+(fractionalBits : ℝ) ≤ C'*(1+Real.log ((2:ℝ)^b/τ))^k' ∧
          (∀ y : Qubits (P.seedBits+m*b),
            let u : ℕ → ℤ := fun i => if (inputs i).any y then -1 else 0
            safe (rword*2) u code ∧ ∀ j,
              (-(2:ℤ)^(rword*2-1) ≤ reValue y j ∧
                run u code (reReg j) = reValue y j+(2:ℤ)^(rword*2-1)) ∧
              (-(2:ℤ)^(rword*2-1) ≤ imValue y j ∧
                run u code (imReg j) = imValue y j+(2:ℤ)^(rword*2-1))) ∧
          let d : ℕ := 2^b
          let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
          let Y := Qubits (P.seedBits+m*b)
          let r0 := Real.sqrt τ/2000
          ∃ (kpow : ℕ) (A : Y → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
            (jmax : Y → Fin d)
            (R : Matrix.unitaryGroup (Fin d) ℂ → Fin d → Matrix (Fin d) (Fin d) ℂ),
            400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(kpow+1) ∧
            (∀ y : Y, IsSelfAdjoint (A y) ∧
              (∀ i, ‖((A y)^(kpow+1)) (section5_coordinate_ket i)‖ ≤
                ‖((A y)^(kpow+1)) (section5_coordinate_ket (jmax y))‖) ∧
              F (WithLp.toLp 2 (fun i : Qubits b =>
                (reValue y i : ℂ)/(2:ℂ)^fractionalBits +
                  Complex.I * ((imValue y i : ℂ)/(2:ℂ)^fractionalBits))) =
                ((A y)^(kpow+1)) (section5_coordinate_ket (jmax y))) ∧
            (∀ V j, ‖R V j - columnProjector V.val j‖ ≤ r0/((d:ℝ)+1)) ∧
            ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
              let B := Matrix.vecMulVec (F u).ofLp (star (F u).ofLp)
              let rounded (x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d) :=
                (((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1
              MeasurableSet {x | 2*r0 < ‖B - rounded x‖} ∧
              ∀ r : Qubits P.seedBits, ∀ x : Fin m → Qubits b,
                ‖A (Fin.append r (PureTomography.flatSamples x)) - rankOne ℂ (F u) (F u)‖ =
                  ‖B-rounded (fun j => (V (seed r j),bitsEquivFin b (x j)))‖ := by sorry
