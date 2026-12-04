-- Prove2me | Theorems.hex_95.hex_61.Thm_PositivityTheory_CW_d3
-- name    : PositivityTheory.CW.d3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:49.081908+00:00
-- url     : https://prove2.me/theorems/956161ab-8076-5ded-9e8f-5a1ea43ac04b
-- title:
--   CW: d3
-- statement:
--   The CW construction uses the d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/ZetaClassicalZeroFreeRegion.lean#L61-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/ZetaClassicalZeroFreeRegion.lean#L61-L180

import Definitions.hex_f9.hex_46.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ExistsNormingFunctional
import Definitions.hex_d2.hex_c1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ZetaClassicalZeroFreeRegion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open PositivityTheory PositivityTheory.CW

theorem PositivityTheory.CW.d3 : D3 := by sorry
