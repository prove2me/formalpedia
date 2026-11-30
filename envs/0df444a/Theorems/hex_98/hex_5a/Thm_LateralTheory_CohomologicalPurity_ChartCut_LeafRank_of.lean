-- Prove2me | Theorems.hex_98.hex_5a.Thm_LateralTheory_CohomologicalPurity_ChartCut_LeafRank_of
-- name    : LateralTheory.CohomologicalPurity.ChartCut.LeafRank_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:32:50.416575+00:00
-- url     : https://prove2.me/theorems/985a7249-3485-59ff-babf-ed0e0130e7f6
-- title:
--   Chart Cut: Leaf Rank of
-- statement:
--   The Chart Cut construction uses the Leaf Rank of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRankPf.lean#L41-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRankPf.lean#L41-L91

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_77.hex_91.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRankPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafRankPf

theorem LateralTheory.CohomologicalPurity.ChartCut.LeafRank_of : LateralTheory.CohomologicalPurity.ChartCut.LeafRank := by sorry
