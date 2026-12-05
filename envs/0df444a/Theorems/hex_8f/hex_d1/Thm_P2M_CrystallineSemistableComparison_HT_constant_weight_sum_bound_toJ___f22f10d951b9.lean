-- Prove2me | Theorems.hex_8f.hex_d1.Thm_P2M_CrystallineSemistableComparison_HT_constant_weight_sum_bound_toJ___f22f10d951b9
-- name    : P2M_CrystallineSemistableComparison_HT_constant_weight_sum_bound_toJ___f22f10d951b9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:42:21.684804+00:00
-- url     : https://prove2.me/theorems/8fd19e86-dd4a-523f-901f-e87868158c50
-- title:
--   P2 M Crystalline Semistable Comparison HT constant weight sum bound to J   f22f10d951b9: P2 M Crystalline Semistable Comparison HT constant weight sum bound to J   f22f10d951b9
-- statement:
--   The P2 M Crystalline Semistable Comparison HT constant weight sum bound to J   f22f10d951b9 construction uses the P2 M Crystalline Semistable Comparison HT constant weight sum bound to J   f22f10d951b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/IsFirstChernJBaseChange.lean#L78-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/IsFirstChernJBaseChange.lean#L78-L88

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_22.hex_ce.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Zar2
import Definitions.hex_9f.hex_4f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernJBaseChange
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.constant_weight_sum_bound
open CH Pb GlobalTheory.CompanionTheory
variable {b : Base} {L : b.Fun} {Λ : Type} [CommRing Λ] (c : Λ →+* b.R)

theorem P2M_CrystallineSemistableComparison_HT_constant_weight_sum_bound_toJ___f22f10d951b9 (Q : ObjectProperty (Thick L)) (T : Q.FullSubcategory) : Function.Bijective ((toJ c Q).τ T) := by sorry

alias «CrystallineSemistableComparison».«HT».«constant_weight_sum_bound».«toJ_τ» := P2M_CrystallineSemistableComparison_HT_constant_weight_sum_bound_toJ___f22f10d951b9
