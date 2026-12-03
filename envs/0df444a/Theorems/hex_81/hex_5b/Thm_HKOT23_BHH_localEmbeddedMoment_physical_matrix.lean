-- Prove2me | Theorems.hex_81.hex_5b.Thm_HKOT23_BHH_localEmbeddedMoment_physical_matrix
-- name    : HKOT23.BHH.localEmbeddedMoment_physical_matrix
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:28.975069+00:00
-- url     : https://prove2.me/theorems/815b9151-da0b-532a-a00a-345f5abccc24
-- title:
--   The moment of an embedded gate is its exact physical two-site placement
-- statement:
--   Let $b\ge2$, let $e\in\operatorname{Fin}(b-1)$ be an open-chain edge, let $k\in\mathbb N$, and put $r=k+1$. For $U\in U(4)$, let $\iota_e(U)\in U(2^b)$ be the unitary placed on physical wires $(e,e+1)$, and let $M_{d,k}(V)$ be the paired matrix of $V^{\otimes r}\otimes\overline V^{\otimes r}$ in quantum dimension $d$. Let $\mathcal R_{b,k}$ reindex the global moment indices into physical site words using the circuit's fixed bit order, and let $\mathcal S_e$ place a two-site moment matrix on that ordered edge. Then
--   $$\mathcal R_{b,k}\bigl(M_{2^b,k}(\iota_e(U))\bigr)=\mathcal S_e\bigl(\mathcal R_{2,k}(M_{4,k}(U))\bigr).$$
--   The moment-site alphabet is $(\operatorname{Fin}(r)\to\operatorname{Fin}(2))^2$, so both sides are matrices on $2^{2br}$ site-word coordinates.
--
--   This is an exact placement identity for the actual embedded unitary, with identity on every untouched physical site. It supplies the coordinate bridge for averaging the local gate moment.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23PhysicalMomentPlacement.lean, lines 66–80 (source module Solutions.HKOT23PhysicalMomentPlacement). Supporting local-coordinate and Haar-averaging infrastructure for the actual BHH16 moment Hamiltonian (28)–(29), https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_dd.hex_7c.Def_HKOT23Verified_HKOT23PhysicalMomentCoordinates
import Definitions.hex_6c.hex_4c.Def_HKOT23Verified_HKOT23PhysicalMomentPlacement
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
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
import Theorems.hex_95.hex_ed.Thm_HKOT23_BHH_localEmbeddedMoment_physical_entry
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.localEmbeddedMoment_physical_matrix {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ)
    (U : Matrix.unitaryGroup (Fin 4) ℂ) :
    HKOT23.BHH.reindexMatrixCLM (HKOT23.BHH.physicalMomentChainEquiv k b)
      (HKOT23.tpeMomentMatrix (k := k) (HKOT23.BHH.localEmbeddedUnitary hb edge U).val)=
      HKOT23.BHH.sitePlacementCLM (HKOT23.BHH.adjacentWires hb edge)
        (HKOT23.BHH.reindexMatrixCLM (HKOT23.BHH.physicalMomentChainEquiv k 2) (HKOT23.tpeMomentMatrix (k := k) U.val)) := by sorry
