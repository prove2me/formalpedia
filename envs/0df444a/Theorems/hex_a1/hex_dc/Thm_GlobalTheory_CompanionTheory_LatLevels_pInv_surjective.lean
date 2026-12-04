-- Prove2me | Theorems.hex_a1.hex_dc.Thm_GlobalTheory_CompanionTheory_LatLevels_pInv_surjective
-- name    : GlobalTheory.CompanionTheory.LatLevels.pInv_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:21:43.932898+00:00
-- url     : https://prove2.me/theorems/a1dc1a8c-aa76-54f1-9d58-edc362cf26ec
-- title:
--   Lat Levels: p Inv surjective
-- statement:
--   The Lat Levels construction uses the p Inv surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBSurjective.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBSurjective.lean#L8-L14

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_8e.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatLevels

theorem GlobalTheory.CompanionTheory.LatLevels.pInv_surjective (l : ℕ) [Fact l.Prime] : Function.Surjective (pInv l) := by sorry
