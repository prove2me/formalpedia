-- Prove2me | Theorems.hex_a9.hex_20.Thm_HKOT23_BHH_placedHaarMoment_fixed_iff
-- name    : HKOT23.BHH.placedHaarMoment_fixed_iff
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:09.105432+00:00
-- url     : https://prove2.me/theorems/a920a72c-d5ec-5d31-b6ee-9f333e5fb827
-- title:
--   A placed Haar moment fixes exactly the locally invariant vectors
-- statement:
--   Let $b\ge2$, let $e$ be an adjacent edge of a $b$-qubit chain, and let $k\in\mathbb N$. For $x$ in the Euclidean moment coefficient space of dimension parameter $2^b$, write $P_e=\operatorname{placedHaarMoment}(b,e,k)$ and $U_e$ for a two-qubit unitary $U\in\mathrm U(4)$ embedded at edge $e$. Then
--   $$P_ex=x\quad\Longleftrightarrow\quad\forall U\in\mathrm U(4),\ \operatorname{unitaryMomentMap}(2^b,k,U_e)x=x.$$
--
--   This identifies the fixed space of a local Haar average with invariance under every gate on that edge.
-- source:
--   Local proved source: [Solutions/HKOT23BHHHaarFixedSpace.lean, lines 30–49](/home/krivi/internship/lean/Solutions/HKOT23BHHHaarFixedSpace.lean:30) (source module Solutions.HKOT23BHHHaarFixedSpace). BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_52.hex_37.Def_HKOT23Verified_HKOT23LocalEmbeddingHom
import Definitions.hex_43.hex_9a.Def_HKOT23Verified_HKOT23LocalStepLaw
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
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
import Theorems.hex_b2.hex_0c.Thm_HKOT23_BHH_haar_average_fixed_iff
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.placedHaarMoment_fixed_iff {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1))
    (k : ℕ) (x : EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)) :
    HKOT23.BHH.placedHaarMoment hb edge k x=x ↔
      ∀ U : Matrix.unitaryGroup (Fin 4) ℂ,
        HKOT23.unitaryMomentMap (2^b) k (HKOT23.BHH.localEmbeddedUnitary hb edge U) x=x := by sorry
