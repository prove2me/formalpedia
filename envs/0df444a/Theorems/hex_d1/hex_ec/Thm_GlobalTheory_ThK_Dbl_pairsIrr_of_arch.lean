-- Prove2me | Theorems.hex_d1.hex_ec.Thm_GlobalTheory_ThK_Dbl_pairsIrr_of_arch
-- name    : GlobalTheory.ThK.Dbl.pairsIrr_of_arch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:27:39.568653+00:00
-- url     : https://prove2.me/theorems/d1ec3088-88d7-5b3a-93a3-0bd63efd3148
-- title:
--   Dbl: pairs Irr of arch
-- statement:
--   The Dbl construction uses the pairs Irr of arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/PairsIrrOfArch.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/PairsIrrOfArch.lean#L10-L11

import Definitions.hex_5d.hex_bc.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsB
import Definitions.hex_63.hex_76.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PolFin
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_5c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsIrrOfArch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl

theorem GlobalTheory.ThK.Dbl.pairsIrr_of_arch (hO : PositivityTheory.ThKF.ArchOp) : PairsIrr := by sorry
