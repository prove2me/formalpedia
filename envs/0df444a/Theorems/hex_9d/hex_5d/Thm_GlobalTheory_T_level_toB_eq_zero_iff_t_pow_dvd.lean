-- Prove2me | Theorems.hex_9d.hex_5d.Thm_GlobalTheory_T_level_toB_eq_zero_iff_t_pow_dvd
-- name    : GlobalTheory.T.level_toB_eq_zero_iff_t_pow_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:38:20.668577+00:00
-- url     : https://prove2.me/theorems/9d5d56b9-4ab0-5d9a-9a1e-b235e86f3143
-- title:
--   T: level to B eq zero iff t pow dvd
-- statement:
--   The T construction uses the level to B eq zero iff t pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBEqZeroIffTPowDvdStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBEqZeroIffTPowDvdStatement.lean#L6-L7

import Mathlib
import Definitions.hex_10.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBEqZeroIffTPowDvd
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_8e.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBEqZeroIffTPowDvdStatement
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

theorem GlobalTheory.T.level_toB_eq_zero_iff_t_pow_dvd : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), ∀ x : (per l K).P, (lev h k).toB x = 0 ↔ ∃ y : (per l K).P, (x : (per l K).B) = (per l K).tB ^ k * y := by sorry
