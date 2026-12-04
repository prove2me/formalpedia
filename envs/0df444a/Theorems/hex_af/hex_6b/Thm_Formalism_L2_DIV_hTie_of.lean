-- Prove2me | Theorems.hex_af.hex_6b.Thm_Formalism_L2_DIV_hTie_of
-- name    : Formalism.L2.DIV.hTie_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:07:01.169468+00:00
-- url     : https://prove2.me/theorems/af6b717a-2219-5b27-a720-7ea74544dc2a
-- title:
--   DIV: h Tie of
-- statement:
--   The DIV construction uses the h Tie of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L341-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L341-L345

import Mathlib
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_e8.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ShiftIdealSgFl
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Definitions.hex_9c.hex_33.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Col
import Definitions.hex_15.hex_65.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieOp
import Definitions.hex_15.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieMu
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
variable {D : D7}

theorem Formalism.L2.DIV.hTie_of (L : SizeData₂ D) (Z : DivX D) (Csz : ℝ) (u : D.what₂.Word) (κ : InfinitePlace D.what₂.LL → ℝ) (hu : ℝ)
    (hk : ∀ σ, Z.kapR σ = κ (InfinitePlace.mk σ))
    (hnum : hu = SZbP D L Csz u + (∑ j ∈ SizeData₂.lifts D, kernelPlaceMeanBound D L Csz u j) - ∑ j ∈ SizeData₂.lifts D, L6lo D L Csz j)
    (hh : D.div.h u = hExpl6 D L Z Csz u) : hu - Formalism.DivisionValues.meanLog κ = D.div.h u := by sorry
