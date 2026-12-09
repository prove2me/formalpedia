-- Prove2me | Theorems.hex_7a.hex_78.Thm_HKOT23_rounded_batch_boolean_program
-- name    : HKOT23.rounded_batch_boolean_program
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:07:00.244488+00:00
-- url     : https://prove2.me/theorems/7a7859ef-50fb-5bde-b315-5155e9aba148
-- title:
--   Bounded Boolean program for the rounded HKOT estimator and powered readout
-- statement:
--   Fix a rational basis walk with common denominator a power of five per trajectory, as in the rational seeded tomography interface. Given a seed and complete outcome transcript, there is a uniform-size bounded-width Boolean circuit whose outputs are fixed-point components of a largest column of a suitable power of the Hermitian rounded sample estimator. The decoded column equals the exact powered column. The rounded estimator agrees with the entrywise truncation of the rational outcome projectors followed by dyadic batch averaging. The statement includes the operator-norm approximation and measurability guarantees required by concentration. The gate and width bounds are polynomial in the dimension divided by the tolerance and its logarithm, respectively.
-- source:
--   Haah et al., https://arxiv.org/abs/2302.14066, Appendix C (finite-arithmetic implementation lemma)

import Mathlib
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_dc.hex_3b.Def_QAlgorithms_Defs_SchurUnitaryEnsembles
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator

open Classical in
theorem HKOT23.rounded_batch_boolean_program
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
        ∃ (width fractionalBits outCount : ℕ)
          (c : BoolCircuit (P.seedBits+m*b) outCount)
          (real imag : Qubits b → Fin width ↪ Fin outCount),
          c.WellFormed ∧
          ((3*c.size+2*outCount : ℕ):ℝ) ≤ C'*((2:ℝ)^b/τ)^k' ∧
          (width : ℝ)+(fractionalBits : ℝ) ≤ C'*(1+Real.log ((2:ℝ)^b/τ))^k' ∧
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
                (fpVal width fractionalBits (c.eval y ∘ real i) : ℂ) +
                  Complex.I * (fpVal width fractionalBits (c.eval y ∘ imag i) : ℂ))) =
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
