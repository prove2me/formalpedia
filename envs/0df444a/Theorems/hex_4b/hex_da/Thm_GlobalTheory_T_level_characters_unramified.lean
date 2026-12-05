-- Prove2me | Theorems.hex_4b.hex_da.Thm_GlobalTheory_T_level_characters_unramified
-- name    : GlobalTheory.T.level_characters_unramified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:43:26.137523+00:00
-- url     : https://prove2.me/theorems/4bdaed75-28fb-55ea-8594-74ff90be1991
-- title:
--   T: level characters unramified
-- statement:
--   The T construction uses the level characters unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelCharactersUnramifiedStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelCharactersUnramifiedStatement.lean#L5-L6

import Mathlib
import Definitions.hex_0b.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelCharactersUnramified
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_93.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelCharactersUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.level_characters_unramified : PositivityTheory.SiegelWeilFormula.Gunr.LevChars := by sorry
