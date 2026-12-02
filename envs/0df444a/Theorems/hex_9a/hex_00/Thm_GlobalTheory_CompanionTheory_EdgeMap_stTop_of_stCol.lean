-- Prove2me | Theorems.hex_9a.hex_00.Thm_GlobalTheory_CompanionTheory_EdgeMap_stTop_of_stCol
-- name    : GlobalTheory.CompanionTheory.EdgeMap.stTop_of_stCol
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:27:20.475176+00:00
-- url     : https://prove2.me/theorems/9a001a8a-056e-5590-8674-b43a113fd734
-- title:
--   Edge Map: st Top of st Col
-- statement:
--   The Edge Map construction uses the st Top of st Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StTopOfStCol.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StTopOfStCol.lean#L7-L22

import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_98.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StTopOfStCol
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

theorem GlobalTheory.CompanionTheory.EdgeMap.stTop_of_stCol : CrystallineSemistableComparison.E.StCol → CrystallineSemistableComparison.E.StTop := by sorry
