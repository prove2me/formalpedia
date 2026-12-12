-- Prove2me | Theorems.hex_9f.hex_0b.Thm_HKOT23_finite_tomography_executable_rounded_batch
-- name    : HKOT23.finite_tomography_executable_rounded_batch
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-05T21:30:03.924382+00:00
-- url     : https://prove2.me/theorems/9f0b4fca-7965-5c77-bfc7-d9c7ef289945
-- title:
--   Executable finite HKOT batch with exact deterministic rounded decoder semantics
-- statement:
--   Construct the finite circuit implementation of HKOT tomography, with independent uniform binary seed blocks, executable basis circuits, rounded projectors, and a deterministic reversible decoder. On every labeled measurement transcript, the decoded matrix is valid and agrees in rank-one approximation error with the rounded empirical matrix for that transcript. The circuit also returns a maximum-norm powered column to the prescribed precision. The statement exposes the exact per-transcript semantics independently of the statistical guarantee.
-- source:
--   Haah, Kothari, O’Donnell and Tang, arXiv:2302.14066v2, Appendix C, exact finite-seed implementation of the measured basis/outcome estimator.

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator
open scoped ENNReal

open Classical in
theorem HKOT23.finite_tomography_executable_rounded_batch :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∃ (m : ℕ) (P : HKOT23.PureTomography b m),
        P.HasSelectionSemantics ∧
        (m : ℝ) ≤ C*(2:ℝ)^b/τ ∧
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) ∧
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k ∧
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k ∧
        let d := 2^b
        let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
        let Z := Qubits (P.seedBits+m*b+P.workspace)
        ∃ (kpow : ℕ) (A : Z → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
          (jmax : Z → Fin d) (valid : Z → Prop),
          400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(kpow+1) ∧
          (∀ z, valid z → IsSelfAdjoint (A z) ∧
            (∀ i, ‖((A z)^(kpow+1)) (section5_coordinate_ket i)‖ ≤
              ‖((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖) ∧
            ‖F (P.rawEstimate z) - ((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖ ≤
              (Real.sqrt τ/48) * ‖((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖) ∧
          let r0 := Real.sqrt τ/2000
          let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
          let lam := (((1/(d:ℝ)^100)/2)*r0^(2*p))/
            (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
          ∃ (H : IncoherentPurity.Adaptive.HaarBasis d)
            (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
            (R : Matrix.unitaryGroup (Fin d) ℂ → Fin d → Matrix (Fin d) (Fin d) ℂ),
            IsProbabilityMeasure μ ∧ 0 < m ∧
            16*145920*(204*(d:ℝ))/r0^2 ≤ (m:ℝ) ∧
            (∀ V j, ‖R V j - columnProjector V.val j‖ ≤ r0/((d:ℝ)+1)) ∧
            (∀ s : ℕ, s ≤ 2*p →
              ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) ∧
            ∃ (h : ℕ) (seed : Qubits P.seedBits ≃ (Fin m → Qubits h))
              (V : Qubits h → Matrix.unitaryGroup (Fin d) ℂ),
              μ = (Fintype.card (Qubits h):ℝ≥0∞)⁻¹ • ∑ r : Qubits h, Measure.dirac (V r) ∧
              ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
                let B := Matrix.vecMulVec (F u).ofLp (star (F u).ofLp)
                let rounded (x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d) :=
                  (((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1
                Measurable (fun z => ENNReal.ofReal (singleBornWeight (F u) z)) ∧
                MeasurableSet {x | 2*r0 < ‖B - rounded x‖} ∧
                (∀ r j x, singleBornWeight (F u) (V (seed r j),bitsEquivFin b x) =
                  Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) x)) ∧
                ∀ r : Qubits P.seedBits, ∀ x : Fin m → Qubits b,
                  ∃ z : Z, valid z ∧
                    Complex.normSq (P.post.unitary z (P.input r x)) = 1 ∧
                    ‖A z - rankOne ℂ (F u) (F u)‖ =
                      ‖B - rounded (fun j => (V (seed r j),bitsEquivFin b (x j)))‖ := by sorry
