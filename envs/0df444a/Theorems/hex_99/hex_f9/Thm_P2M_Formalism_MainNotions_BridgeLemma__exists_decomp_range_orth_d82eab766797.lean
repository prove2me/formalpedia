-- Prove2me | Theorems.hex_99.hex_f9.Thm_P2M_Formalism_MainNotions_BridgeLemma__exists_decomp_range_orth_d82eab766797
-- name    : P2M_Formalism_MainNotions_BridgeLemma__exists_decomp_range_orth_d82eab766797
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:59:46.646833+00:00
-- url     : https://prove2.me/theorems/99f9fc1c-ec46-554c-b68a-fe3d61fa5aa5
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  exists decomp range orth d82eab766797: P2 M Formalism Main Notions Bridge Lemma  exists decomp range orth d82eab766797
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  exists decomp range orth d82eab766797 construction uses the P2 M Formalism Main Notions Bridge Lemma  exists decomp range orth d82eab766797 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExtendByIdentitySymmFixOrth.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExtendByIdentitySymmFixOrth.lean#L120-L124

import Definitions.hex_16.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfGluingFacts
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_80.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExtendByIdentitySymmFixOrth
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__exists_decomp_range_orth_d82eab766797 (x : (VS D).V) : ∃ (w : (D.sp.X 0).V) (b : (VS D).V),
    b ∈ orth (hS D) (LinearMap.range (D.sp.iXY 0)) ∧ x = D.sp.iXY 0 w + b := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«exists_decomp_range_orth» := P2M_Formalism_MainNotions_BridgeLemma__exists_decomp_range_orth_d82eab766797
