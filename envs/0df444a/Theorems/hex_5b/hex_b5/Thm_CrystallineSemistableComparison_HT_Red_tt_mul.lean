-- Prove2me | Theorems.hex_5b.hex_b5.Thm_CrystallineSemistableComparison_HT_Red_tt_mul
-- name    : CrystallineSemistableComparison.HT.Red.tt_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:36:42.795979+00:00
-- url     : https://prove2.me/theorems/5bb567bb-9d0c-5bbb-ad5b-fed790dbd742
-- title:
--   Red: tt mul
-- statement:
--   The Red construction uses the tt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/ReductionCommutesTMor.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/ReductionCommutesTMor.lean#L103-L107

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_8c.hex_07.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ReductionCommutesTMor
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
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris Formalism.Per6
universe w w' v u v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.Red
open CH PAlg B
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)

theorem CrystallineSemistableComparison.HT.Red.tt_mul (ht : TFil l) (P : PAlg l ⥤ Type) {r r' : ℕ} (k : ℕ) (e : r + k = r') (n : ℕ) (T : El P)
    (x : (modF (AcrEl P n)).obj T) (hx : x ∈ (TT P r n).S T) : tA l ^ k • x ∈ (TT P r' n).S T := by sorry
