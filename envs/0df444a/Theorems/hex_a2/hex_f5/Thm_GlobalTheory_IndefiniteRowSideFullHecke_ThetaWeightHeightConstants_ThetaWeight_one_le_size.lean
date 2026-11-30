-- Prove2me | Theorems.hex_a2.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaWeightHeightConstants_ThetaWeight_one_le_size
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.ThetaWeight.one_le_size
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:32:26.244554+00:00
-- url     : https://prove2.me/theorems/a2f5fe28-99f5-54ff-9a76-9f10c42ee193
-- title:
--   Theta Weight: one le size
-- statement:
--   The Theta Weight construction uses the one le size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/ThetaWeightHeightConstants.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/ThetaWeightHeightConstants.lean#L171-L174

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
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.ThetaWeight
variable {D : D7} {j : Lift D.R}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.ThetaWeight.one_le_size {G : ThetaWeight D j} (h : G.Dominant) : 1 ≤ G.size := by sorry
