-- Prove2me | Theorems.hex_c0.hex_62.Thm_HKOT23_BHH_positive_sum_kernel_iff
-- name    : HKOT23.BHH.positive_sum_kernel_iff
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:22.031812+00:00
-- url     : https://prove2.me/theorems/c062cbc9-e23f-5e56-82ac-85bc5d520997
-- title:
--   The kernel of a positive matrix sum is the common kernel
-- statement:
--   Let $I,J$ be finite sets, let $A_i\in M_J(\mathbb C)$ be positive semidefinite for every $i\in I$, and let $x\in\mathbb C^J$. Then
--   $$\left(\sum_{i\in I}A_i\right)x=0\quad\Longleftrightarrow\quad A_ix=0\ \text{for every }i\in I.$$
--
--   This turns the kernel of the positive local moment Hamiltonian into the intersection of its local kernels.
-- source:
--   Local proved source: [Solutions/HKOT23BHHGroundSpaceIntersection.lean, lines 10–28](/home/krivi/internship/lean/Solutions/HKOT23BHHGroundSpaceIntersection.lean:10) (source module Solutions.HKOT23BHHGroundSpaceIntersection). BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open Matrix

theorem HKOT23.BHH.positive_sum_kernel_iff {I J : Type*} [Fintype I] [Fintype J]
    (A : I → Matrix J J ℂ) (hA : ∀ i,(A i).PosSemidef) (x : J → ℂ) :
    (∑ i,A i)*ᵥx=0 ↔ ∀ i,(A i)*ᵥx=0 := by sorry
