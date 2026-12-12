-- Prove2me | Theorems.hex_8e.hex_48.Thm_HKOT23_finite_tomography_rounded_batch_compilation
-- name    : HKOT23.finite_tomography_rounded_batch_compilation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-04T10:19:42.028841+00:00
-- url     : https://prove2.me/theorems/8e487007-0b4b-56d1-999c-3026f2971d8f
-- title:
--   Compile a finite randomized tomography batch and its rounded matrix and power-column decoder
-- statement:
--   Construct the finite sampler and reversible decoder with the HKOT sample, seed, gate and width budgets. The finite sampler induces a basis law with the stated moment approximation. Each measured column projector is approximated at the stated deterministic tolerance. The compiled transcript law assigns to valid accurate matrix decodes at least the mass of the corresponding good event for the rounded batch estimator. The estimate’s power-column certificate is retained, and no numerical upper bound on the bad batch probability is assumed.
-- source:
--   Haah, Kothari, O’Donnell and Tang, arXiv:2302.14066v2 Appendix C, Eq. (103) and approximate unitary-design implementation. Finite reversible output interface used in Krivcenko, Nguyen and de Wolf, Theorem 5.6.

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

open Classical in
theorem HKOT23.finite_tomography_rounded_batch_compilation :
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
            ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
              1 - (HKOT23.measuredBatchLaw m μ (F u)).real
                {x | 2*r0 < ‖Matrix.vecMulVec (F u).ofLp (star (F u).ofLp) -
                  ((((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1)‖} ≤
                (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                  ∑ r : Qubits P.seedBits, ∑ x : Fin m → Qubits b,
                    (∏ j, Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) (x j))) *
                      ∑ z : Z,
                        if valid z ∧ ‖A z-rankOne ℂ (F u) (F u)‖ ≤ Real.sqrt τ/1000
                        then Complex.normSq (P.post.unitary z (P.input r x)) else 0 := by sorry
