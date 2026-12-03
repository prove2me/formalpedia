-- Prove2me | Theorems.hex_5b.hex_44.Thm_HKOT23_BHH_spectralComplement_range
-- name    : HKOT23.BHH.spectralComplement_range
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:38.029048+00:00
-- url     : https://prove2.me/theorems/5b441151-ac8d-553b-8e85-d2f61c3d679f
-- title:
--   Range of the spectral complement equals the kernel
-- statement:
--   Let A be a Hermitian complex matrix on a finite index set. Let S(A) be the spectral projection onto its nonzero eigenvalues. Then $$\operatorname{range}(I-S(A))=\ker A.$$ Both sides are subspaces of the ordinary coordinate vector space. This identifies the zero-energy spectral projector with the kernel without assuming positivity or a quantitative spectral gap.
-- source:
--   Solutions/HKOT23HamiltonianGroundProjection.lean, spectralComplement_range; finite-dimensional spectral calculus supporting BHH16 ground projections.

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_29.hex_99.Thm_HKOT23_BHH_spectralSupport_factorization
import Theorems.hex_97.hex_44.Thm_HKOT23_BHH_spectralSupport_mul
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.spectralComplement_range {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    LinearMap.range (1-HKOT23.BHH.spectralSupport A hA).mulVecLin=LinearMap.ker A.mulVecLin := by sorry
