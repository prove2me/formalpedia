-- Prove2me | Theorems.hex_d8.hex_bd.Thm_CrystallineSemistableComparison_Pb_Kap_RestrictedLevelComparison_dOf_lev
-- name    : CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison.dOf_lev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:46:39.093485+00:00
-- url     : https://prove2.me/theorems/d8bd7dd7-1bf3-5461-ab8a-c03a2d8ae901
-- title:
--   Restricted Level Comparison: d Of lev
-- statement:
--   The Restricted Level Comparison construction uses the d Of lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/RestrictionInclusions/PullHcId.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/RestrictionInclusions/PullHcId.lean#L32-L36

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
variable (S : LevSys (per l K)) (hS : S.Good) (hC : ∀ m, (S.L m).CrisOK)
open CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison

theorem CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison.dOf_lev (m n : ℕ) (y : (PAlg.base l).Acr n) :
    (dOf S hS hC m n).ρ y = lnMap (S.dA m) l le_rfl ((dOf S hS hC (m + 1) n).ρ y) := by sorry
