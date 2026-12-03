-- Prove2me | Theorems.hex_95.hex_ed.Thm_HKOT23_BHH_localEmbeddedMoment_physical_entry
-- name    : HKOT23.BHH.localEmbeddedMoment_physical_entry
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:57.719309+00:00
-- url     : https://prove2.me/theorems/95eda05c-5e14-57cd-9620-c880814f2807
-- title:
--   Exact embedded moment entries in physical site coordinates
-- statement:
--   Let $b\ge2$, $k\in\mathbb N$, $e\in\{0,\ldots,b-2\}$, and $U\in\mathrm U(4)$. Let $U_e$ be the actual embedded gate on the physical wire pair $w_e=\operatorname{adjacentWires}(b,e)$, and let $M_k(V)=\operatorname{tpeMomentMatrix}(V)$ be the paired moment matrix of tensor order $k+1$. For site-coordinate configurations $x,y$, each assigning a pair of length-$(k+1)$ binary words to every physical site, put $r_e(x)=\Phi_{k,2}^{-1}(j\mapsto x_{w_e(j)})$, where $\Phi_{k,a}=\operatorname{physicalMomentChainEquiv}(k,a)$. Then
--   $$\bigl(\operatorname{reindex}_{\Phi_{k,b}}M_k(U_e)\bigr)_{x,y}=\begin{cases}(M_k(U))_{r_e(x),r_e(y)},&x_j=y_j\ \text{for all }j\notin\operatorname{ran}w_e,\\0,&\text{otherwise}.\end{cases}$$
--
--   This proves that the embedded moment acts by the local two-site moment and the identity on untouched sites in the actual physical bit ordering.
-- source:
--   Local proved source: [Solutions/HKOT23PhysicalLocalMoments.lean, theorem at line 44](/home/krivi/internship/lean/Solutions/HKOT23PhysicalLocalMoments.lean:44) (source module Solutions.HKOT23PhysicalLocalMoments). Local exact physical-coordinate restriction and embedded moment entry calculation for the actual adjacent circuit gates, supporting the BHH16 moment-Hamiltonian program. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_dd.hex_7c.Def_HKOT23Verified_HKOT23PhysicalMomentCoordinates
import Definitions.hex_e9.hex_08.Def_HKOT23Verified_HKOT23SparseMomentFeatures
import Definitions.hex_a6.hex_dc.Def_HKOT23Verified_HKOT23SparseMomentIndices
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
import Theorems.hex_44.hex_dd.Thm_HKOT23_BHH_sparseEntryEmbedding_moment
import Theorems.hex_4c.hex_e7.Thm_HKOT23_BHH_sparseMomentAllowed_physical
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

open Classical in

theorem HKOT23.BHH.localEmbeddedMoment_physical_entry {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ)
    (U : Matrix.unitaryGroup (Fin 4) ℂ)
    (x y : Fin b → ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2))) :
    section5_reindex_hom (HKOT23.BHH.physicalMomentChainEquiv k b)
      (HKOT23.tpeMomentMatrix (k := k) (HKOT23.BHH.localEmbeddedUnitary hb edge U).val) x y=
      if ∀ j : Fin b,j ∉ Set.range (HKOT23.BHH.adjacentWires hb edge) → x j=y j then
        HKOT23.tpeMomentMatrix (k := k) U.val
          ((HKOT23.BHH.physicalMomentChainEquiv k 2).symm (fun j => x (HKOT23.BHH.adjacentWires hb edge j)))
          ((HKOT23.BHH.physicalMomentChainEquiv k 2).symm (fun j => y (HKOT23.BHH.adjacentWires hb edge j)))
      else 0 := by sorry
