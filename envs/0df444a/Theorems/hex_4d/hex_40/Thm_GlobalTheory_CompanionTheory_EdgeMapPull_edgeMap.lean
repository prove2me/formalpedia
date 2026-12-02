-- Prove2me | Theorems.hex_4d.hex_40.Thm_GlobalTheory_CompanionTheory_EdgeMapPull_edgeMap
-- name    : GlobalTheory.CompanionTheory.EdgeMapPull.edgeMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:27:19.42015+00:00
-- url     : https://prove2.me/theorems/4d404eb6-9d14-58a0-ba6b-24e3bde66023
-- title:
--   Edge Map Pull: edge Map
-- statement:
--   The Edge Map Pull construction uses the edge Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullCZsmul.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullCZsmul.lean#L52-L55

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_25.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullCZsmul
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
open GlobalTheory.CompanionTheory.EdgeMapPull

theorem GlobalTheory.CompanionTheory.EdgeMapPull.edgeMap : CrystallineSemistableComparison.E.EdgeMap := by sorry
