-- Prove2me | Theorems.hex_b1.hex_11.Thm_CrystallineSemistableComparison_Pb_Kap_DividedPowerLiftFacts_dividedPowerFiltration_bot
-- name    : CrystallineSemistableComparison.Pb.Kap.DividedPowerLiftFacts.dividedPowerFiltration_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:36:43.731604+00:00
-- url     : https://prove2.me/theorems/b1117481-c1e2-5157-8bac-7eba509cb646
-- title:
--   Divided Power Lift Facts: divided Power Filtration bot
-- statement:
--   The Divided Power Lift Facts construction uses the divided Power Filtration bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/CgLift.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/CgLift.lean#L28-L45

import Mathlib
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_59.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CgLift
import Theorems.hex_eb.hex_b4.Thm_GlobalTheory_CompanionTheory_FinOverO_dividedPowerFiltration_bot
import Theorems.hex_c5.hex_75.Thm_GlobalTheory_CompanionTheory_GrForm_dividedPowerFiltration_bot
import Theorems.hex_cf.hex_59.Thm_GlobalTheory_CompanionTheory_KIso_dividedPowerFiltration_bot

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
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {m : ℕ}
open CrystallineSemistableComparison.Pb.Kap.DividedPowerLiftFacts

theorem CrystallineSemistableComparison.Pb.Kap.DividedPowerLiftFacts.dividedPowerFiltration_bot (r : ℕ) (hr : 1 ≤ r) : pdP (dividedPowersBot (OK l K)) r = ⊥ := by sorry
