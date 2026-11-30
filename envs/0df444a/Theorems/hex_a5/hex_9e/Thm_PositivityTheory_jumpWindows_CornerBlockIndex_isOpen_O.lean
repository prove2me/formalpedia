-- Prove2me | Theorems.hex_a5.hex_9e.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_isOpen_O
-- name    : PositivityTheory.jumpWindows.CornerBlockIndex.isOpen_O
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:52:42.043045+00:00
-- url     : https://prove2.me/theorems/a59eaa1e-0183-52f5-a76a-515c549d5ab5
-- title:
--   Corner Block Index: is Open O
-- statement:
--   The Corner Block Index construction uses the is Open O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/IntegralMem.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/IntegralMem.lean#L14-L21

import Definitions.hex_ae.hex_1f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_BlockIndexEqCornerIff
import Definitions.hex_09.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_IntegralMem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.CornerBlockIndex
variable {ι : Type} {a m : ℕ}
variable [Fintype ι]

theorem PositivityTheory.jumpWindows.CornerBlockIndex.isOpen_O (hm : m + 1 < a) : IsOpen (O ι hm) := by sorry
