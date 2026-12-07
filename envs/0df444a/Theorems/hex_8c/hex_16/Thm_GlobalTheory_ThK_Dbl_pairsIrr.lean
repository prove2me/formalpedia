-- Prove2me | Theorems.hex_8c.hex_16.Thm_GlobalTheory_ThK_Dbl_pairsIrr
-- name    : GlobalTheory.ThK.Dbl.pairsIrr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:48.682921+00:00
-- url     : https://prove2.me/theorems/8c1663fd-0da4-5a20-84a9-c87a30c524d1
-- title:
--   Dbl: pairs Irr
-- statement:
--   The Dbl construction uses the pairs Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/PairsFin.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/PairsFin.lean#L9-L9

import Definitions.hex_5c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsIrrOfArch
import Definitions.hex_7d.hex_e9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanEvaluationVector
import Definitions.hex_68.hex_80.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_TendstoIndMul
import Definitions.hex_0f.hex_a6.Def_Development_WeilBound_ThetaLifts_SmallCones_SoStab
import Definitions.hex_67.hex_f1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapid
import Definitions.hex_98.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl

theorem GlobalTheory.ThK.Dbl.pairsIrr : PairsIrr := by sorry
