-- Prove2me | Theorems.hex_a1.hex_a7.Thm_P2M_CrystallineSemistableComparison_HT_pull_id__8d121fe75ae9
-- name    : P2M_CrystallineSemistableComparison_HT_pull_id__8d121fe75ae9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:24:25.355492+00:00
-- url     : https://prove2.me/theorems/a1a7716c-48b8-5e96-ae89-10598e47c462
-- title:
--   P2 M Crystalline Semistable Comparison HT pull id  8d121fe75ae9: P2 M Crystalline Semistable Comparison HT pull id  8d121fe75ae9
-- statement:
--   The P2 M Crystalline Semistable Comparison HT pull id  8d121fe75ae9 construction uses the P2 M Crystalline Semistable Comparison HT pull id  8d121fe75ae9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/TfBaseField.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/TfBaseField.lean#L131-L135

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Definitions.hex_d3.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_SplitField
import Definitions.hex_fc.hex_2e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_gr_aff
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_CompanionTheory_GrForm_gr_aff
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb CH CrystallineSemistableComparison.Auxff
variable {K : Type} [CommRing K] {X Y Z : Scheme.{0}}

theorem P2M_CrystallineSemistableComparison_HT_pull_id__8d121fe75ae9 (q : X ⟶ Spec (CommRingCat.of K)) (hu : 𝟙 X ≫ q = q) (a n : ℕ) (x : Hdg q a n) : pullH (𝟙 X) hu a n x = x := by sorry

alias «CrystallineSemistableComparison».«HT».«pull_id'» := P2M_CrystallineSemistableComparison_HT_pull_id__8d121fe75ae9
