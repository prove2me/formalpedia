-- Prove2me | Theorems.hex_92.hex_c1.Thm_CrystallineSemistableComparison_Pb_G3_pow_close
-- name    : CrystallineSemistableComparison.Pb.G3.pow_close
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:55:14.123483+00:00
-- url     : https://prove2.me/theorems/92c1c38f-9a2a-5291-a593-a3c01ebe9c4f
-- title:
--   G3: pow close
-- statement:
--   The G3 construction uses the pow close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FrobeniusNormBounds/ResiduePadicIntegersToIntegers.lean#L188-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FrobeniusNormBounds/ResiduePadicIntegersToIntegers.lean#L188-L211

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

theorem CrystallineSemistableComparison.Pb.G3.pow_close (a b : OC l) (c : ℝ) (h : ‖((a - b : OC l) : ℂ_[l])‖ ≤ c) (m : ℕ) :
    ‖((a ^ l ^ m - b ^ l ^ m : OC l) : ℂ_[l])‖ ≤ max ‖(l : ℂ_[l])‖ (c ^ l ^ m) := by sorry
