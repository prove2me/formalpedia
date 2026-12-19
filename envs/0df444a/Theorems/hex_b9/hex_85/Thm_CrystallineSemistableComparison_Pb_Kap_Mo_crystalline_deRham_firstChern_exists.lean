-- Prove2me | Theorems.hex_b9.hex_85.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_crystalline_deRham_firstChern_exists
-- name    : CrystallineSemistableComparison.Pb.Kap.Mo.crystalline_deRham_firstChern_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:51:33.948308+00:00
-- url     : https://prove2.me/theorems/b985186a-a6c1-5c23-8d85-a10dc062fb69
-- title:
--   Mo: crystalline de Rham first Chern exists
-- statement:
--   The Mo construction uses the crystalline de Rham first Chern exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/RhoActionCup/RhoFinal.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/RhoActionCup/RhoFinal.lean#L105-L109

import Definitions.hex_b6.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFirstChernFormula
import Definitions.hex_7d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFinal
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
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap CrystallineSemistableComparison.Pb.Kap.Mo
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (S : LevSys (per l K)) (hS : S.Good) (hC : ∀ m, (S.L m).CrisOK)
variable [FiniteDimensional ℚ_[l] K]

theorem CrystallineSemistableComparison.Pb.Kap.Mo.crystalline_deRham_firstChern_exists : ∃ L : KapL (l := l) (K := K) Amp, LieComplementChartContDiffAt L := by sorry
