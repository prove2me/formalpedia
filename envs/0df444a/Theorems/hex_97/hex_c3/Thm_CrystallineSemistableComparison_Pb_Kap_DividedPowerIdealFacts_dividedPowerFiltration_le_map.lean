-- Prove2me | Theorems.hex_97.hex_c3.Thm_CrystallineSemistableComparison_Pb_Kap_DividedPowerIdealFacts_dividedPowerFiltration_le_map
-- name    : CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts.dividedPowerFiltration_le_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:34:50.375671+00:00
-- url     : https://prove2.me/theorems/97c33f02-f60b-529e-869b-a1ccff7b0d25
-- title:
--   Divided Power Ideal Facts: divided Power Filtration le map
-- statement:
--   The Divided Power Ideal Facts construction uses the divided Power Filtration le map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/CgBasis.lean#L43-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/CgBasis.lean#L43-L88

import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_5e.hex_1b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CgBasis
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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

theorem CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts.dividedPowerFiltration_le_map (γ : DividedPowers I) (δ : DividedPowers J) (f : A →+* B) (hf : IsDPMorphism γ δ f)
    (hJ : J = I.map f) (r : ℕ) : pdP δ r ≤ (pdP γ r).map f := by sorry
