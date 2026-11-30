-- Prove2me | Theorems.hex_57.hex_a0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaWeightHeightConstants_wittIndexOf_isGreatest
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.wittIndexOf_isGreatest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:16:20.356451+00:00
-- url     : https://prove2.me/theorems/57a039f0-7313-54d5-9679-247a65d098fb
-- title:
--   Theta Weight Height Constants: witt Index Of is Greatest
-- statement:
--   The Theta Weight Height Constants construction uses the witt Index Of is Greatest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/ThetaWeightHeightConstants.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/ThetaWeightHeightConstants.lean#L36-L47

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants
open Formalism.BasicNotions NumberField

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.wittIndexOf_isGreatest {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) :
    IsGreatest (isotropicDims S) (wittIndexOf S) := by sorry
