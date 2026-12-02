-- Prove2me | Theorems.hex_d3.hex_ca.Thm_CrystallineSemistableComparison_E_firstChern_cocycle_naturality
-- name    : CrystallineSemistableComparison.E.firstChern_cocycle_naturality
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:57:55.347167+00:00
-- url     : https://prove2.me/theorems/d3ca837e-c784-53ff-965d-01712bdbdc22
-- title:
--   E: first Chern cocycle naturality
-- statement:
--   The E construction uses the first Chern cocycle naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/Inputs.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/Inputs.lean#L30-L30

import Mathlib
import Definitions.hex_a6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveCechDescentCohomology
import Definitions.hex_58.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeZeroOfDvd
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGenerated
import Definitions.hex_64.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSec
import Definitions.hex_62.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistResolutionPairingSpecAndCupUnique
import Definitions.hex_23.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistReductionResolutionMapGenerator
import Definitions.hex_f1.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplitting
import Definitions.hex_16.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddi
import Definitions.hex_26.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EvExt
import Definitions.hex_ef.hex_9e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_Inputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GlobalTheory.EtC
open CrystallineSemistableComparison CrystallineSemistableComparison.E

theorem CrystallineSemistableComparison.E.firstChern_cocycle_naturality : InC1 := by sorry
