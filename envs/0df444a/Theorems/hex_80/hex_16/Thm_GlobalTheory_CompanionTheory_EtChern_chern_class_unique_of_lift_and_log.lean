-- Prove2me | Theorems.hex_80.hex_16.Thm_GlobalTheory_CompanionTheory_EtChern_chern_class_unique_of_lift_and_log
-- name    : GlobalTheory.CompanionTheory.EtChern.chern_class_unique_of_lift_and_log
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:44:08.063528+00:00
-- url     : https://prove2.me/theorems/80164553-9b48-5c6d-8ea8-b40cb5bfb96e
-- title:
--   Et Chern: chern class unique of lift and log
-- statement:
--   The Et Chern construction uses the chern class unique of lift and log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernClassUniqueOfLiftAndLog.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernClassUniqueOfLiftAndLog.lean#L14-L26

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_b0.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernClassUniqueOfLiftAndLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtChern

theorem GlobalTheory.CompanionTheory.EtChern.chern_class_unique_of_lift_and_log : CrystallineSemistableComparison.E.LiftEx → CrystallineSemistableComparison.E.LogEx → CrystallineSemistableComparison.E.FirstChernUniqueEtale := by sorry
