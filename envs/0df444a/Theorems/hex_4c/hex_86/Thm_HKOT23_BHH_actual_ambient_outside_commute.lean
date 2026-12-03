-- Prove2me | Theorems.hex_4c.hex_86.Thm_HKOT23_BHH_actual_ambient_outside_commute
-- name    : HKOT23.BHH.actual_ambient_outside_commute
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:04.165401+00:00
-- url     : https://prove2.me/theorems/4c862e17-cc8c-5a29-93b9-d84ae8f8ad77
-- title:
--   Actual Haar interactions give outside-window martingale commutation
-- statement:
--   Let $b\ge2$, $k\in\mathbb N$, and $\ell\ge1$. On the original full-chain moment space, put $P_e=\operatorname{placedHaarMoment}(b,e,k)$, let $G_n$ be the common fixed-space projection for edges below $n$, and set $D_j=G_j-G_{j+1}$. Let $Q_i$ project onto the common fixed space of the whole prefix through edge $i$ when $i<2\ell$, and of the last $\ell$ edges through $i$ otherwise. If $i,j<b-1$ and $j\notin\{a<b-1:a\le i<a+2\ell\}$, then
--   $$D_jQ_i=Q_iD_j.$$
--
--   This discharges the outside-window commutation condition for the actual Haar interactions; it makes no mixing or positive-gap assertion.
-- source:
--   Local proved source: [Solutions/HKOT23AmbientMomentHamiltonian.lean, theorem at line 101](/home/krivi/internship/lean/Solutions/HKOT23AmbientMomentHamiltonian.lean:101) (source module Solutions.HKOT23AmbientMomentHamiltonian). Local identification of actual restricted BHH moment Hamiltonians with common fixed-space projections in one original ambient chain space. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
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
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_ea.hex_30.Thm_HKOT23_BHH_ambientWindowGround_outside_commute
import Theorems.hex_e9.hex_a7.Thm_HKOT23_BHH_placedHaarMoment_commute
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.actual_ambient_outside_commute {b : ℕ} (hb : 2 ≤ b) (k ell : ℕ)
    (hell : 0 < ell) (i j : Fin (b-1))
    (hji : j ∉ HKOT23.BHH.backwardWindow (b-1) (2*ell) i) :
    HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k)) j*
        HKOT23.BHH.ambientWindowGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) ell i=
      HKOT23.BHH.ambientWindowGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) ell i*
        HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k)) j := by sorry
