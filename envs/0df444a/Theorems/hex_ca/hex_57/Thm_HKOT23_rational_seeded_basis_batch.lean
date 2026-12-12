-- Prove2me | Theorems.hex_ca.hex_57.Thm_HKOT23_rational_seeded_basis_batch
-- name    : HKOT23.rational_seeded_basis_batch
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T12:13:23.394115+00:00
-- url     : https://prove2.me/theorems/ca57941d-69c3-5229-9016-cdffa18336ea
-- title:
--   Finite HKOT basis sampler with a rational local-word certificate
-- statement:
--   Construct the independent local-walk basis sampler and its coherent selection circuit. The sampler uses uniform seed blocks, has the required Haar moment accuracy and copy budget, and implements the exact Born measurement weights. Each selected unitary is certified as the product of a fixed rational gate table whose code words are read from specified seed wires. The batch size is a power of two.
-- source:
--   Haah, Kothari, O’Donnell and Tang, arXiv:2302.14066v2, Appendix C; Brandão, Harrow and Horodecki, arXiv:1208.0692v4, Corollary 7.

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
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator
open scoped ENNReal

open Classical in
theorem HKOT23.rational_seeded_basis_batch :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∃ (m : ℕ) (P : PureTomography b m),
        P.HasSelectionSemantics ∧
        (m : ℝ) ≤ C*(2:ℝ)^b/τ ∧
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∃ hbatch : ℕ, m = 2^hbatch) ∧
        let d : ℕ := 2^b
        let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
        let r0 := Real.sqrt τ/2000
        let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
        let lam := (((1/(d:ℝ)^100)/2)*r0^(2*p))/
          (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
        ∃ (H : IncoherentPurity.Adaptive.HaarBasis d)
          (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
          (h : ℕ) (seed : Qubits P.seedBits ≃ (Fin m → Qubits h))
          (V : Qubits h → Matrix.unitaryGroup (Fin d) ℂ),
          IsProbabilityMeasure μ ∧ 0 < m ∧
          16*145920*(204*(d:ℝ))/r0^2 ≤ (m:ℝ) ∧
          (∀ s : ℕ, s ≤ 2*p →
            ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) ∧
          μ = (Fintype.card (Qubits h):ℝ≥0∞)⁻¹ • ∑ r : Qubits h, Measure.dirac (V r) ∧
          (∀ u : EuclideanSpace ℂ (Qubits b),
            Measurable (fun z => ENNReal.ofReal (singleBornWeight (F u) z)) ∧
            ∀ r j x, singleBornWeight (F u) (V (seed r j),bitsEquivFin b x) =
              Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) x)) ∧
          ∃ (L h₀ : ℕ) (loc : Fin m → Fin L → Fin h₀ ↪ Fin P.seedBits)
            (num : Qubits h₀ → Section5IntegerMatrix d),
            (L:ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ)) ∧
            (2:ℝ)^h₀ ≤ C*(b+1)^k ∧
            (∀ w, (num w).Bounded 5) ∧
            ∀ r j, (V (seed r j)).val = ((5:ℂ)^L)⁻¹ •
              ((List.ofFn (fun t : Fin L => num (r ∘ loc j t))).foldl
                (fun A B => B.mul A) (Section5IntegerMatrix.one d)).toRational.toComplex := by sorry
