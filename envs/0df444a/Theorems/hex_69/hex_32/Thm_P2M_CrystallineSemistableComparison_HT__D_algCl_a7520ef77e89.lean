-- Prove2me | Theorems.hex_69.hex_32.Thm_P2M_CrystallineSemistableComparison_HT__D_algCl_a7520ef77e89
-- name    : P2M_CrystallineSemistableComparison_HT__D_algCl_a7520ef77e89
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:39:02.819834+00:00
-- url     : https://prove2.me/theorems/69321fa3-f012-5409-8f57-0e06d300c92b
-- title:
--   P2 M Crystalline Semistable Comparison HT  D alg Cl a7520ef77e89: P2 M Crystalline Semistable Comparison HT  D alg Cl a7520ef77e89
-- statement:
--   The P2 M Crystalline Semistable Comparison HT  D alg Cl a7520ef77e89 construction uses the P2 M Crystalline Semistable Comparison HT  D alg Cl a7520ef77e89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/CrisSurj.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/CrisSurj.lean#L37-L37

import Mathlib
import Definitions.hex_71.hex_f5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ToYIsFirstChernIff
import Definitions.hex_2f.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_GaloisTTransform
import Definitions.hex_a4.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmoothQ
import Definitions.hex_c7.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_RedInEx
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_60.hex_69.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CrisSurj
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb Pb.Kap PAlg
variable (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))

theorem P2M_CrystallineSemistableComparison_HT__D_algCl_a7520ef77e89 (x : PadicAlgCl l) : θD l (algClToBdR l x) = clToC l x := by sorry

alias «CrystallineSemistableComparison».«HT».«θD_algCl» := P2M_CrystallineSemistableComparison_HT__D_algCl_a7520ef77e89
