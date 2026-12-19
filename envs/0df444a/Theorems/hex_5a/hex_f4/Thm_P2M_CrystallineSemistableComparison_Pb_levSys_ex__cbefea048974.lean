-- Prove2me | Theorems.hex_5a.hex_f4.Thm_P2M_CrystallineSemistableComparison_Pb_levSys_ex__cbefea048974
-- name    : P2M_CrystallineSemistableComparison_Pb_levSys_ex__cbefea048974
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:50:30.941084+00:00
-- url     : https://prove2.me/theorems/5af463f8-3900-58ca-85ad-26791c904fcf
-- title:
--   P2 M Crystalline Semistable Comparison Pb lev Sys ex  cbefea048974: P2 M Crystalline Semistable Comparison Pb lev Sys ex  cbefea048974
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb lev Sys ex  cbefea048974 construction uses the P2 M Crystalline Semistable Comparison Pb lev Sys ex  cbefea048974 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/CrystallineDeRhamFirstChernExists.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/CrystallineDeRhamFirstChernExists.lean#L24-L24

import Mathlib
import Definitions.hex_7d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFinal
import Definitions.hex_29.hex_9d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_LatLink
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_da.hex_a4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LieComplementChartContDiffAt
import Definitions.hex_cd.hex_8d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ExistsLim
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_0d.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_CrystallineDeRhamFirstChernExists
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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
open Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem P2M_CrystallineSemistableComparison_Pb_levSys_ex__cbefea048974 [FiniteDimensional ℚ_[l] K] : ∃ S : LevSys (per l K), S.Good ∧ ∀ m, (S.L m).CrisOK := by sorry

alias «CrystallineSemistableComparison».«Pb».«levSys_ex'» := P2M_CrystallineSemistableComparison_Pb_levSys_ex__cbefea048974
