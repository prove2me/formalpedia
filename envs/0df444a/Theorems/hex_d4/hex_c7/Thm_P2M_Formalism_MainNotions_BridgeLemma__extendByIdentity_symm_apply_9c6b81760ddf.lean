-- Prove2me | Theorems.hex_d4.hex_c7.Thm_P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_symm_apply_9c6b81760ddf
-- name    : P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_symm_apply_9c6b81760ddf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:11:59.848423+00:00
-- url     : https://prove2.me/theorems/d4c7d2b5-ccd9-53ea-8e48-3b7e2f7ed647
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  extend By Identity symm apply 9c6b81760ddf: P2 M Formalism Main Notions Bridge Lemma  extend By Identity symm apply 9c6b81760ddf
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  extend By Identity symm apply 9c6b81760ddf construction uses the P2 M Formalism Main Notions Bridge Lemma  extend By Identity symm apply 9c6b81760ddf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExtendByIdentitySymmFixOrth.lean#L143-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExtendByIdentitySymmFixOrth.lean#L143-L146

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

theorem P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_symm_apply_9c6b81760ddf (γ : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) (w : (D.sp.X 0).V) (b : (VS D).V)
    (hb : b ∈ orth (hS D) (LinearMap.range (D.sp.iXY 0))) :
    (extendByIdentity D γ).symm (D.sp.iXY 0 w + b) = D.sp.iXY 0 (γ.symm w) + b := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«extendByIdentity_symm_apply» := P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_symm_apply_9c6b81760ddf
