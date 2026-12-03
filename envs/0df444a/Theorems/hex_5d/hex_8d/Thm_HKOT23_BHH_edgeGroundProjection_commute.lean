-- Prove2me | Theorems.hex_5d.hex_8d.Thm_HKOT23_BHH_edgeGroundProjection_commute
-- name    : HKOT23.BHH.edgeGroundProjection_commute
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:28.728411+00:00
-- url     : https://prove2.me/theorems/5d8d080c-7560-5cef-8768-2362064e67cd
-- title:
--   Commuting interaction families have commuting ground projections
-- statement:
--   Let $E$ be a finite-dimensional complex inner-product space and $P_j:E\to E$ bounded self-adjoint operators indexed by a set $J$. Let $s,t\subseteq J$ be finite and suppose $P_iP_j=P_jP_i$ for every $i\in s$, $j\in t$. If $G_a$ projects orthogonally onto $\bigcap_{j\in a}\ker(P_j-I)$, then
--   $$G_sG_t=G_tG_s.$$
--
--   This proves commutation of regional ground projections from pairwise commutation of their interactions.
-- source:
--   Local proved source: [Solutions/HKOT23AmbientGroundSpaces.lean, theorem at line 85](/home/krivi/internship/lean/Solutions/HKOT23AmbientGroundSpaces.lean:85) (source module Solutions.HKOT23AmbientGroundSpaces). Local common-fixed-space and projection lemmas for the ambient-space Nachtergaele martingale argument used in BHH16. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_dc.hex_cb.Def_HKOT23Verified_HKOT23AmbientGroundSpaces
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
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
variable {J E : Type*} [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem HKOT23.BHH.edgeGroundProjection_commute (P : J → E →L[ℂ] E)
    (hP : ∀ j,IsSelfAdjoint (P j)) (s t : Finset J)
    (hcomm : ∀ i ∈ s,∀ j ∈ t,P i*P j=P j*P i) :
    HKOT23.BHH.edgeGroundProjection P s*HKOT23.BHH.edgeGroundProjection P t=
      HKOT23.BHH.edgeGroundProjection P t*HKOT23.BHH.edgeGroundProjection P s := by sorry
