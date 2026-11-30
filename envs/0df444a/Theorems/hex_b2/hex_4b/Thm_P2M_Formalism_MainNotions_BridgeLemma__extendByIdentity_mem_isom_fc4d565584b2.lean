-- Prove2me | Theorems.hex_b2.hex_4b.Thm_P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_mem_isom_fc4d565584b2
-- name    : P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_mem_isom_fc4d565584b2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:18:09.899485+00:00
-- url     : https://prove2.me/theorems/b24b89e6-0c0c-5992-a695-5e67b5b464fb
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  extend By Identity mem isom fc4d565584b2: P2 M Formalism Main Notions Bridge Lemma  extend By Identity mem isom fc4d565584b2
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  extend By Identity mem isom fc4d565584b2 construction uses the P2 M Formalism Main Notions Bridge Lemma  extend By Identity mem isom fc4d565584b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExtendByIdentitySymmFixOrth.lean#L135-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExtendByIdentitySymmFixOrth.lean#L135-L141

import Definitions.hex_16.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfGluingFacts
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_80.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExtendByIdentitySymmFixOrth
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

theorem P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_mem_isom_fc4d565584b2 (γ : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) (hγ : γ ∈ isom (D.sp.X 0).hT) :
    extendByIdentity D γ ∈ isom (VS D).hT := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«extendByIdentity_mem_isom» := P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_mem_isom_fc4d565584b2
