-- Prove2me | Theorems.hex_6a.hex_1c.Thm_PositivityTheory_ThKEnd_Two_pI_cont
-- name    : PositivityTheory.ThKEnd.Two.pI_cont
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:41:13.787883+00:00
-- url     : https://prove2.me/theorems/6a1c3d64-fca8-577c-944a-e49433c07c33
-- title:
--   Two: p I cont
-- statement:
--   The Two construction uses the p I cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L62-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L62-L62

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups
variable (K : Type) [Field K] [NumberField K]

theorem PositivityTheory.ThKEnd.Two.pI_cont : Continuous (pI K) := by sorry
