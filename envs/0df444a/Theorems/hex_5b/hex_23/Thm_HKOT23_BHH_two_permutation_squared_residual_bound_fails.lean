-- Prove2me | Theorems.hex_5b.hex_23.Thm_HKOT23_BHH_two_permutation_squared_residual_bound_fails
-- name    : HKOT23.BHH.two_permutation_squared_residual_bound_fails
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:07.420919+00:00
-- url     : https://prove2.me/theorems/5b23266a-e743-5379-945c-e791c2686167
-- title:
--   A two-permutation counterexample to the squared-overlap residual bound
-- statement:
--   Let $v_\pi=2^{-1}\operatorname{vec}(P_\pi)$ for the two tensor-factor permutations $\pi\in S_2$ in local dimension $2$, and let $s=(0\ 1)$ be the swap. For every positive integer $\ell$,
--   $$\left\|\mathrm{overlapResidual}(v,\ell,s)\right\|_{\rm op}>\sum_{\pi\in S_2\setminus\{s\}}|\langle v_\pi,v_s\rangle|^{2\ell}.$$
--
--   This disproves the displayed intermediate squared-overlap estimate for these actual normalized permutation vectors. It motivates the valid $\ell$-power estimate and enlarged mixing window; it does not assert failure of the design theorem.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHTwoPermutationOverlap.lean`, lines 53–90 (module `Solutions.HKOT23BHHTwoPermutationOverlap`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_01.hex_4f.Def_HKOT23Verified_HKOT23BHHPermutationAlgebra
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_5a.hex_c3.Def_HKOT23Verified_HKOT23BHHTwoPermutationOverlap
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
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_05.hex_8e.Thm_HKOT23_BHH_permutationVector_inner
import Theorems.hex_af.hex_19.Thm_HKOT23_BHH_permutationVector_norm_one
import Theorems.hex_ea.hex_dd.Thm_HKOT23_BHH_single_overlap_term_not_squared
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

theorem HKOT23.BHH.two_permutation_squared_residual_bound_fails (ell : ℕ) (hell : 0 < ell) :
    ¬ ‖HKOT23.BHH.overlapResidual (HKOT23.BHH.permutationVector 2 2) ell (Equiv.swap 0 1)‖ ≤
      ∑ π ∈ Finset.univ.erase (Equiv.swap (0:Fin 2) 1),
        ‖inner ℂ (HKOT23.BHH.permutationVector 2 2 π)
          (HKOT23.BHH.permutationVector 2 2 (Equiv.swap 0 1))‖^(2*ell) := by sorry
