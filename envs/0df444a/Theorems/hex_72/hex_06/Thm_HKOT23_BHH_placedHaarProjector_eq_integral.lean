-- Prove2me | Theorems.hex_72.hex_06.Thm_HKOT23_BHH_placedHaarProjector_eq_integral
-- name    : HKOT23.BHH.placedHaarProjector_eq_integral
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:08.888702+00:00
-- url     : https://prove2.me/theorems/7206d2be-7dd8-5895-9e03-2292d3237c80
-- title:
--   The placed Haar projector is the matrix integral of actual embedded moments
-- statement:
--   Let $b\ge2$, $e\in\operatorname{Fin}(b-1)$, and $k\in\mathbb N$. Let $H_4$ be normalized Haar measure on $U(4)$, let $\iota_e$ place a two-qubit unitary on physical wires $(e,e+1)$, and let $M_{2^b,k}$ be the paired $(k+1)$-copy moment matrix in quantum dimension $2^b$. The actual placed Haar projector satisfies
--   $$P_{e,k}=\int_{U(4)}M_{2^b,k}(\iota_e(U))\,dH_4(U).$$
--   The Bochner integral is taken in the finite-dimensional space of matrices indexed by $\mathcal M_{2^b,k}$, whose cardinality is $(2^b)^{2(k+1)}$.
--
--   The identity follows by moving the continuous matrix-coordinate map through the defining operator-valued Haar integral. It identifies the actual projection in its original global moment coordinates.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23PhysicalMomentPlacement.lean, lines 82–97 (source module Solutions.HKOT23PhysicalMomentPlacement). Supporting local-coordinate and Haar-averaging infrastructure for the actual BHH16 moment Hamiltonian (28)–(29), https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_43.hex_9a.Def_HKOT23Verified_HKOT23LocalStepLaw
import Definitions.hex_6c.hex_4c.Def_HKOT23Verified_HKOT23PhysicalMomentPlacement
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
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
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.placedHaarProjector_eq_integral {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    HKOT23.BHH.placedHaarProjector hb edge k=
      ∫ U : Matrix.unitaryGroup (Fin 4) ℂ,
        HKOT23.tpeMomentMatrix (k := k) (HKOT23.BHH.localEmbeddedUnitary hb edge U).val
          ∂QAlgorithms.Schur.unitaryHaar 4 := by sorry
