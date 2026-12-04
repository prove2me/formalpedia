-- Prove2me | Theorems.hex_a4.hex_d0.Thm_Formalism_L2_DIV_linkDIV_at_words
-- name    : Formalism.L2.DIV.linkDIV_at_words
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:07:38.828958+00:00
-- url     : https://prove2.me/theorems/a4d03cfb-8e77-53dd-8029-986df608848c
-- title:
--   DIV: link DIV at words
-- statement:
--   The DIV construction uses the link DIV at words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L327-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L327-L339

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
import Theorems.hex_34.hex_d7.Thm_Formalism_MainNotions_WeightDegreeSizes_h11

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

theorem Formalism.L2.DIV.linkDIV_at_words (L : SizeData₂ D) (Z : DivX D) (Csz C Cabs CH : ℝ)
    (hh : ∀ u, D.div.h u = hExpl6 D L Z Csz u) (hW : ∀ u, WordFacts L C Cabs u) (h5 : Compl3 L Z Csz C)
    (hH : Formalism.MainNotions.LocalQuadraticParts.FrameNumberBound D L Z Csz CH) (h11 : Formalism.MainNotions.LocalQuadraticParts.adm11 D L C) (h13 : Formalism.MainNotions.LocalQuadraticParts.adm13 D)
    (hBR : D.BuRational) (hRR : D.RRFull) (hZ : L.ZeroAbove) : LinkDIV_at L C Cabs CH := by sorry
