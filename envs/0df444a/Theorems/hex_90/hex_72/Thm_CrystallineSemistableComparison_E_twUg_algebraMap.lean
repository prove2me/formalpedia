-- Prove2me | Theorems.hex_90.hex_72.Thm_CrystallineSemistableComparison_E_twUg_algebraMap
-- name    : CrystallineSemistableComparison.E.twUg_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:43:27.588452+00:00
-- url     : https://prove2.me/theorems/9072a5bc-f950-5b22-9be1-852d60a1a74d
-- title:
--   E: tw Ug algebra Map
-- statement:
--   The E construction uses the tw Ug algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/EtaleComparisonMapOfFacts.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/EtaleComparisonMapOfFacts.lean#L25-L29

import Mathlib
import Definitions.hex_ea.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_MapUgCToUg
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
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
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH GlobalTheory.EtC
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.E.twUg_algebraMap (σ : Gal(PadicAlgCl l/K)) (A : PAlg l) (x : (PAlg.tw σ A).U) :
    twUg σ A (algebraMap _ _ x) = algebraMap _ _ (PAlg.twU σ A x) := by sorry
