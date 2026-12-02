-- Prove2me | Theorems.hex_a4.hex_e6.Thm_GlobalTheory_CompanionTheory_EdgeMap_repConc_of_inputs
-- name    : GlobalTheory.CompanionTheory.EdgeMap.repConc_of_inputs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:27:18.859568+00:00
-- url     : https://prove2.me/theorems/a4e6c14c-8193-5365-8a6e-a7fcb1e89d16
-- title:
--   Edge Map: rep Conc of inputs
-- statement:
--   The Edge Map construction uses the rep Conc of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepConcOfInputs.lean#L8-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepConcOfInputs.lean#L8-L45

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_76.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepConcOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeMap

theorem GlobalTheory.CompanionTheory.EdgeMap.repConc_of_inputs : CrystallineSemistableComparison.E.EvExt → CrystallineSemistableComparison.E.InSch → CrystallineSemistableComparison.E.RepBasic → CrystallineSemistableComparison.E.RepConc := by sorry
