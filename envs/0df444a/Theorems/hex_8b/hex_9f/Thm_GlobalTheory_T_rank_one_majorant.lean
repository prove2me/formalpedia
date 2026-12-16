-- Prove2me | Theorems.hex_8b.hex_9f.Thm_GlobalTheory_T_rank_one_majorant
-- name    : GlobalTheory.T.rank_one_majorant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:42:41.848733+00:00
-- url     : https://prove2.me/theorems/8b9f86de-97cd-5b2c-b132-4487c902619c
-- title:
--   T: rank one majorant
-- statement:
--   The T construction uses the rank one majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneMajorantStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneMajorantStatement.lean#L7-L8

import Mathlib
import Definitions.hex_94.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneMajorant
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_13.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneMajorantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.ThTot
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rank_one_majorant : WeilCont → WeilKFin → OrbitMaj → IwaCpt → FockTranslateSchwartzMajorant := by sorry
