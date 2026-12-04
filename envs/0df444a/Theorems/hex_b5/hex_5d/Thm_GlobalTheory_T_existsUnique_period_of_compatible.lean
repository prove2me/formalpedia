-- Prove2me | Theorems.hex_b5.hex_5d.Thm_GlobalTheory_T_existsUnique_period_of_compatible
-- name    : GlobalTheory.T.existsUnique_period_of_compatible
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:37:26.188752+00:00
-- url     : https://prove2.me/theorems/b55df0ee-020e-5cd8-8167-64a67b03159b
-- title:
--   T: exists Unique period of compatible
-- statement:
--   The T construction uses the exists Unique period of compatible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniquePeriodOfCompatibleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniquePeriodOfCompatibleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a5.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniquePeriodOfCompatible
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_24.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniquePeriodOfCompatibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existsUnique_period_of_compatible : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M), ∀ y : ∀ m, ((levSys h).L m).B, (∀ m, (levSys h).dB m (y (m + 1)) = y m) → ∃! x : (per l K).P, ∀ m, ((levSys h).L m).toB x = y m := by sorry
