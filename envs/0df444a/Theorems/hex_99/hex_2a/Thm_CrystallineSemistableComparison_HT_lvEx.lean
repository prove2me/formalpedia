-- Prove2me | Theorems.hex_99.hex_2a.Thm_CrystallineSemistableComparison_HT_lvEx
-- name    : CrystallineSemistableComparison.HT.lvEx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:45:54.661133+00:00
-- url     : https://prove2.me/theorems/992abfe8-a2dd-5dda-a4a9-7a273cd76d7d
-- title:
--   HT: lv Ex
-- statement:
--   The HT construction uses the lv Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/LvLink.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/LvLink.lean#L14-L15

import Mathlib
import Definitions.hex_60.hex_69.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CrisSurj
import Definitions.hex_29.hex_9d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_LatLink
import Definitions.hex_60.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_LvLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.HT

theorem CrystallineSemistableComparison.HT.lvEx (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] : LvEx l K := by sorry
