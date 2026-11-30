-- Prove2me | Theorems.hex_93.hex_e6.Thm_GlobalTheory_ThLoc_cm1
-- name    : GlobalTheory.ThLoc.cm1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T12:41:43.584373+00:00
-- url     : https://prove2.me/theorems/93e6679f-dbc6-5805-832e-a878f23b9c75
-- title:
--   Th Loc: cm1
-- statement:
--   The Th Loc construction uses the cm1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JInvNormLeOne.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JInvNormLeOne.lean#L10-L23

import Mathlib
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_62.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFieldCmCurvesUnitDiscriminant
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_c2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JInvNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMCurves
open GlobalTheory GlobalTheory.ThLoc

theorem GlobalTheory.ThLoc.cm1 : Formalism.L2.Th1.CM.JInvariantIntegrality := by sorry
