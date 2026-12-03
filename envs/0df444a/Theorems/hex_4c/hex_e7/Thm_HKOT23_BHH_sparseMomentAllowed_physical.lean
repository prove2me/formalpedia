-- Prove2me | Theorems.hex_4c.hex_e7.Thm_HKOT23_BHH_sparseMomentAllowed_physical
-- name    : HKOT23.BHH.sparseMomentAllowed_physical
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:45.725688+00:00
-- url     : https://prove2.me/theorems/4ce76ae1-1631-5e08-bc78-261f4dbde612
-- title:
--   The moment sparsity condition is equality on untouched physical sites
-- statement:
--   Let $b\ge2$, let $e\in\{0,\ldots,b-2\}$, let $k\in\mathbb N$, and let $x,y\in\operatorname{MomentIndex}(2^b,k)$. Let $A_e=\operatorname{ran}(\operatorname{adjacentWires}(b,e))$ be the selected physical wire pair and $\Phi=\operatorname{physicalMomentChainEquiv}(k,b)$. The sparse support condition induced by agreement outside the local gate is equivalent to
--   $$\operatorname{sparseMomentAllowed}(\operatorname{localRestAgreement}(b,e),x,y)\quad\Longleftrightarrow\quad\forall j\notin A_e,\ \Phi(x)_j=\Phi(y)_j.$$
--   Each site value contains all $k+1$ left and all $k+1$ right copy bits.
--
--   This expresses the exact support of an embedded moment matrix in physical site coordinates.
-- source:
--   Local proved source: [Solutions/HKOT23PhysicalMomentCoordinates.lean, theorem at line 63](/home/krivi/internship/lean/Solutions/HKOT23PhysicalMomentCoordinates.lean:63) (source module Solutions.HKOT23PhysicalMomentCoordinates). Local coordinate transport using specified basis bijections, including the circuit register physical bit ordering, for the BHH16 ground-space and moment-operator program. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_dd.hex_7c.Def_HKOT23Verified_HKOT23PhysicalMomentCoordinates
import Definitions.hex_a6.hex_dc.Def_HKOT23Verified_HKOT23SparseMomentIndices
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.sparseMomentAllowed_physical {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ)
    (x y : HKOT23.MomentIndex (2^b) k) :
    HKOT23.BHH.sparseMomentAllowed (HKOT23.BHH.localRestAgreement hb edge) x y ↔
      ∀ j : Fin b,j ∉ Set.range (HKOT23.BHH.adjacentWires hb edge) →
        HKOT23.BHH.physicalMomentChainEquiv k b x j=HKOT23.BHH.physicalMomentChainEquiv k b y j := by sorry
