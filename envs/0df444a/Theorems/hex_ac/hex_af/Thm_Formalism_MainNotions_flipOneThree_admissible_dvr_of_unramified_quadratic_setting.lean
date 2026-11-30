-- Prove2me | Theorems.hex_ac.hex_af.Thm_Formalism_MainNotions_flipOneThree_admissible_dvr_of_unramified_quadratic_setting
-- name    : Formalism.MainNotions.flipOneThree.admissible_dvr_of_unramified_quadratic_setting
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:19:34.470852+00:00
-- url     : https://prove2.me/theorems/acaf2705-d014-4ba6-8745-7eb29d197e08
-- title:
--   flip One Three: admissible dvr of unramified quadratic setting
-- statement:
--   The flip One Three construction uses the admissible dvr of unramified quadratic setting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FlipOneThree.lean#L83-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FlipOneThree.lean#L83-L103

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_44.hex_ff.Def_Formalism_MahlerMeasure_WithMargin
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree
open MvPolynomial Finset Formalism.MainNotions.G
attribute [instance] Inst.ringW Inst.domW Inst.dvrW Inst.fieldQ Inst.algW Inst.ring Inst.dom Inst.dvr Inst.fieldK
  Inst.algO

theorem Formalism.MainNotions.flipOneThree.admissible_dvr_of_unramified_quadratic_setting {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (h : UnramifiedQuadraticSetting p n' W Qq O Kf ι σ j w) :
    AdmissibleDVR p n' O := by sorry
