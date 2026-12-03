-- Prove2me | Theorems.hex_8a.hex_fe.Thm_HKOT23_BHH_overlapResidual_norm_le
-- name    : HKOT23.BHH.overlapResidual_norm_le
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:36.505861+00:00
-- url     : https://prove2.me/theorems/8afe420b-c41b-5482-b765-a7e11b8dfc3d
-- title:
--   Direct overlap bound for the BHH tensor residual
-- statement:
--   Let $I,J$ be finite sets, let $v_j\in\mathbb C^I$ have norm one, and let $\ell\in\mathbb N$, $i\in J$. Put $P_j=|v_j\rangle\langle v_j|$ and define the BHH overlap residual
--   $$R_i^{(\ell)}=\sum_{j\ne i}\langle v_j,v_i\rangle^\ell\,|v_j^{\otimes\ell}\rangle\langle v_i^{\otimes\ell}|\otimes P_j(I-P_i).$$
--
--   Then
--   $$\|R_i^{(\ell)}\|_{\rm op}\le\sum_{j\ne i}|\langle v_j,v_i\rangle|^\ell.$$
--
--   This is the direct triangle bound on the actual residual operator in BHH16 (74), with overlap exponent $\ell$.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHOverlapResidual.lean`, lines 67–100 (module `Solutions.HKOT23BHHOverlapResidual`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace

theorem HKOT23.BHH.overlapResidual_norm_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (v : J → EuclideanSpace ℂ I) (hv : ∀ j,‖v j‖=1) (ell : ℕ) (i : J) :
    ‖HKOT23.BHH.overlapResidual v ell i‖ ≤
      ∑ j ∈ Finset.univ.erase i,‖inner ℂ (v j) (v i)‖^ell := by sorry
