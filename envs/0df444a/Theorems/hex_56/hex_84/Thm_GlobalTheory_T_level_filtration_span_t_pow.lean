-- Prove2me | Theorems.hex_56.hex_84.Thm_GlobalTheory_T_level_filtration_span_t_pow
-- name    : GlobalTheory.T.level_filtration_span_t_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:37:40.041186+00:00
-- url     : https://prove2.me/theorems/56845db5-bc6c-5038-a9f4-cc444925b8c9
-- title:
--   T: level filtration span t pow
-- statement:
--   The T construction uses the level filtration span t pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelFiltrationSpanTPowStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelFiltrationSpanTPowStatement.lean#L6-L7

import Mathlib
import Definitions.hex_bf.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFiltrationSpanTPow
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_65.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFiltrationSpanTPowStatement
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

theorem GlobalTheory.T.level_filtration_span_t_pow : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), ∀ (r : ℕ) (t : (per l K).P), (t : (per l K).B) = (per l K).tB → pdP (lev h k).γB r = Ideal.span {(lev h k).toB t ^ r} := by sorry
