-- Prove2me | Theorems.hex_96.hex_d1.Thm_CrystallineSemistableComparison_Pb_Kap_RestrictedLevelComparison_pullHc_id
-- name    : CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison.pullHc_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:46:41.200247+00:00
-- url     : https://prove2.me/theorems/96d156a6-0979-5fa5-bb65-5332670f66e6
-- title:
--   Restricted Level Comparison: pull Hc id
-- statement:
--   The Restricted Level Comparison construction uses the pull Hc id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/RestrictionInclusions/PullHcId.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/RestrictionInclusions/PullHcId.lean#L19-L24

import Mathlib
import Definitions.hex_0d.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RestrictionInclusions_RHofIncl
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_58.hex_af.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RestrictionInclusions_PullHcId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
open CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison

theorem CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison.pullHc_id (M : Model l K) (n j : ℕ) (x : M.Hc false n j) :
    B.pullHc (okToOC l K) (B.schMap (𝟙 M.X) (Category.id_comp _)) false n j x = x := by sorry
