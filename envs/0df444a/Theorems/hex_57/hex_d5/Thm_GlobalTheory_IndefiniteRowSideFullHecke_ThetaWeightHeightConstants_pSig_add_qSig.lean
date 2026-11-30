-- Prove2me | Theorems.hex_57.hex_d5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaWeightHeightConstants_pSig_add_qSig
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.pSig_add_qSig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:21:32.349731+00:00
-- url     : https://prove2.me/theorems/57d56626-2392-51ab-880c-b6dc1b236bfa
-- title:
--   Theta Weight Height Constants: p Sig add q Sig
-- statement:
--   The Theta Weight Height Constants construction uses the p Sig add q Sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/ThetaWeightHeightConstants.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/ThetaWeightHeightConstants.lean#L23-L25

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.pSig_add_qSig {R : Ranks} (j : Lift R) : pSig j + qSig j = R.r := by sorry
