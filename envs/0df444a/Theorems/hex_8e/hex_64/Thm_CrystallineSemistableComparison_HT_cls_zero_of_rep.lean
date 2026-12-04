-- Prove2me | Theorems.hex_8e.hex_64.Thm_CrystallineSemistableComparison_HT_cls_zero_of_rep
-- name    : CrystallineSemistableComparison.HT.cls_zero_of_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:36:27.263268+00:00
-- url     : https://prove2.me/theorems/8e641345-8bc5-5192-9ebc-c31db7c54742
-- title:
--   HT: cls zero of rep
-- statement:
--   The HT construction uses the cls zero of rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/ClsZeroOfRep.lean#L33-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/ClsZeroOfRep.lean#L33-L67

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}

theorem CrystallineSemistableComparison.HT.cls_zero_of_rep {a b : IdF A} (hb : ∀ T, b.S T = ⊥) {n : ℕ} (z : CH.Cn (CH.modF A) n) (hz : CH.d _ n z = 0)
    (h : Rep a b z 0) : (CH.cx (CH.modF A)).cls z hz = 0 := by sorry
