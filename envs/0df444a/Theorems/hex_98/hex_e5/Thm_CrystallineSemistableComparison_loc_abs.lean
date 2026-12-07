-- Prove2me | Theorems.hex_98.hex_e5.Thm_CrystallineSemistableComparison_loc_abs
-- name    : CrystallineSemistableComparison.loc_abs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:03:40.825206+00:00
-- url     : https://prove2.me/theorems/98e5204c-9c6d-5dbd-bcd8-3be801a0fb0f
-- title:
--   Crystalline Semistable Comparison: loc abs
-- statement:
--   The Crystalline Semistable Comparison construction uses the loc abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/IsUOfIsUnit.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/IsUOfIsUnit.lean#L27-L35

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

theorem CrystallineSemistableComparison.loc_abs {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] (f : A →+* B) (hf : Function.Injective f)
    (x y : B) (hx : x ∈ f.range) (hy : y ∈ f.range) (h : x + y ∈ f.range ∧ ∃ z ∈ f.range, (x + y) * z = 1) :
    (x ∈ f.range ∧ ∃ z ∈ f.range, x * z = 1) ∨ (y ∈ f.range ∧ ∃ z ∈ f.range, y * z = 1) := by sorry
