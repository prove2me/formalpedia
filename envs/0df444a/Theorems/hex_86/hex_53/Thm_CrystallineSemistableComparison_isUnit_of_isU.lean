-- Prove2me | Theorems.hex_86.hex_53.Thm_CrystallineSemistableComparison_isUnit_of_isU
-- name    : CrystallineSemistableComparison.isUnit_of_isU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:05:16.149288+00:00
-- url     : https://prove2.me/theorems/8653bedb-5c25-5737-bcef-f08a37921223
-- title:
--   Crystalline Semistable Comparison: is Unit of is U
-- statement:
--   The Crystalline Semistable Comparison construction uses the is Unit of is U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/IsUOfIsUnit.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/IsUOfIsUnit.lean#L21-L25

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.isUnit_of_isU {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Injective f) {a : A}
    (h : ∃ y ∈ f.range, f a * y = 1) : IsUnit a := by sorry
