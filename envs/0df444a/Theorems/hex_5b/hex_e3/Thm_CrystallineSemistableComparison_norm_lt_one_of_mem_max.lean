-- Prove2me | Theorems.hex_5b.hex_e3.Thm_CrystallineSemistableComparison_norm_lt_one_of_mem_max
-- name    : CrystallineSemistableComparison.norm_lt_one_of_mem_max
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:20:44.539107+00:00
-- url     : https://prove2.me/theorems/5be378f8-03a4-5468-9222-170a49fe6c41
-- title:
--   Crystalline Semistable Comparison: norm lt one of mem max
-- statement:
--   The Crystalline Semistable Comparison construction uses the norm lt one of mem max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TiltSectionUnits/NormLtOneOfMemMax.lean#L98-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TiltSectionUnits/NormLtOneOfMemMax.lean#L98-L101

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_09.hex_5b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_ResAbs
import Definitions.hex_2a.hex_2a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_NormLtOneOfMemMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
attribute [local instance] algZ
attribute [local instance] towZ
attribute [local instance] closZ
variable [FiniteDimensional ℚ_[l] K]
attribute [local instance] locZ
attribute [local instance] finZ

theorem CrystallineSemistableComparison.norm_lt_one_of_mem_max {m : OK l K} (hm : m ∈ IsLocalRing.maximalIdeal (OK l K)) :
    ‖((m : K) : PadicAlgCl l)‖ < 1 := by sorry
