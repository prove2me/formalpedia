-- Prove2me | Theorems.hex_d9.hex_f5.Thm_GlobalTheory_T_level_toB_surjective
-- name    : GlobalTheory.T.level_toB_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:37:20.742271+00:00
-- url     : https://prove2.me/theorems/d9f5fc09-4742-5d5a-9e0b-ce591473fdd1
-- title:
--   T: level to B surjective
-- statement:
--   The T construction uses the level to B surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBSurjectiveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBSurjectiveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8e.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBSurjective
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_bb.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBSurjectiveStatement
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

theorem GlobalTheory.T.level_toB_surjective : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), Function.Surjective (lev h k).toB := by sorry
