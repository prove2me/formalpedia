-- Prove2me | Theorems.hex_71.hex_9a.Thm_CrystallineSemistableComparison_Pb_capS_le_univ
-- name    : CrystallineSemistableComparison.Pb.capS_le_univ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:13:28.302877+00:00
-- url     : https://prove2.me/theorems/719adf6b-4398-53c3-a629-ffa051274623
-- title:
--   Pb: cap S le univ
-- statement:
--   The Pb construction uses the cap S le univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/CechDefs.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/CechDefs.lean#L31-L32

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]

theorem CrystallineSemistableComparison.Pb.capS_le_univ {ι : Type} [Fintype ι] (U : ι → ObjectProperty C) (i : ι) : capS U Finset.univ ≤ U i := by sorry
