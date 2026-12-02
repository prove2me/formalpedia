-- Prove2me | Theorems.hex_58.hex_ed.Thm_HKOT23_BHH_integral_matrix_sandwich
-- name    : HKOT23.BHH.integral_matrix_sandwich
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:41.167761+00:00
-- url     : https://prove2.me/theorems/58eddec3-9afe-5084-8d47-e83f3dd8f0d6
-- title:
--   Pulling constant matrix factors outside an entrywise integral
-- statement:
--   Let $(\Omega,\mu)$ be a measure space, $I$ a finite set, and $F:\Omega\to M_I(\mathbb C)$ have integrable entries. For arbitrary constant matrices $A,B\in M_I(\mathbb C)$,
--   $$\left[\int_\Omega (AF(\omega)B)_{ij}\,d\mu(\omega)\right]_{i,j}=A\left[\int_\Omega F(\omega)_{ij}\,d\mu(\omega)\right]_{i,j}B.$$
--
--   This justifies transporting matrix symmetries through the Haar integrals used to characterize moment operators.
-- source:
--   Local proved source: [Solutions/HKOT23HaarMomentInvariance.lean, lines 38–54](/home/krivi/internship/lean/Solutions/HKOT23HaarMomentInvariance.lean:38) (source module Solutions.HKOT23HaarMomentInvariance). Local matrix-integration identity used in the Haar and Schur–Weyl analysis; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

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
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)

theorem HKOT23.BHH.integral_matrix_sandwich {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (F : Ω → Matrix I I ℂ)
    (hF : ∀ i j,Integrable (fun x => F x i j) μ) (A B : Matrix I I ℂ) :
    (Matrix.of fun i j => ∫ x,(A*F x*B) i j ∂μ)=
      A*(Matrix.of fun i j => ∫ x,F x i j ∂μ)*B := by sorry
