-- Prove2me | Theorems.hex_57.hex_c0.Thm_CrystallineSemistableComparison_Pb_Kap_DividedPowerIdealFacts_dpow_mem_pdP
-- name    : CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts.dpow_mem_pdP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:35:08.56493+00:00
-- url     : https://prove2.me/theorems/57c09b09-bdb6-545b-96e0-915384656d2b
-- title:
--   Divided Power Ideal Facts: dpow mem pd P
-- statement:
--   The Divided Power Ideal Facts construction uses the dpow mem pd P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/CgBasis.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/CgBasis.lean#L27-L28

import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_5e.hex_1b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CgBasis
import Theorems.hex_c7.hex_e8.Thm_GlobalTheory_CompanionTheory_ChartAlg_dpow_mem_pdP
import Theorems.hex_e1.hex_46.Thm_GlobalTheory_CompanionTheory_DPFil_dpow_mem_pdP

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts
variable {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}

theorem CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts.dpow_mem_pdP (γ : DividedPowers I) (n : ℕ) {x : A} (hx : x ∈ I) : γ.dpow n x ∈ pdP γ n := by sorry
