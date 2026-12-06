-- Prove2me | Theorems.hex_73.hex_c6.Thm_CrystallineSemistableComparison_HT_one_cup
-- name    : CrystallineSemistableComparison.HT.one_cup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:54:59.523487+00:00
-- url     : https://prove2.me/theorems/73c6a862-b045-5157-af38-af99024e25a8
-- title:
--   HT: one cup
-- statement:
--   The HT construction uses the one cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/FirstChernCocycleAllLevels.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/FirstChernCocycleAllLevels.lean#L41-L45

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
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
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH GlobalTheory.EtC E E.Main
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.HT.one_cup (r : Roots l) (M : Model l K) (n : ℕ) (a : Ht (l ^ n) (sch.obj (gb M)) ((0 : ℕ) : ℤ) 0) :
    (cup (l ^ n) (show Ht (l ^ n) (sch.obj (gb M)) ((0 : ℕ) : ℤ) 0 from one (l ^ n) (sch.obj (gb M))) a).cast
      (n' := ((0 : ℕ) : ℤ)) (i' := 0) (by omega) (add_zero 0) = a := by sorry
