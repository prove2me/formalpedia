-- Prove2me | Theorems.hex_5d.hex_fc.Thm_CrystallineSemistableComparison_Pb_G3_norm_lt_one_of_residue_zero_alt
-- name    : CrystallineSemistableComparison.Pb.G3.norm_lt_one_of_residue_zero_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:54:49.799038+00:00
-- url     : https://prove2.me/theorems/5dfc86bc-359b-57cf-91f6-eacff8bc3ab9
-- title:
--   G3: norm lt one of residue zero alt
-- statement:
--   The G3 construction uses the norm lt one of residue zero alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FrobeniusNormBounds/ResiduePadicIntegersToIntegers.lean#L98-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FrobeniusNormBounds/ResiduePadicIntegersToIntegers.lean#L98-L110

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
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
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.Pb.G3.norm_lt_one_of_residue_zero_alt (r : Res l K) (y : OK l K) (hy : r.ρ y = 0) : ‖((y : K) : PadicAlgCl l)‖ < 1 := by sorry
