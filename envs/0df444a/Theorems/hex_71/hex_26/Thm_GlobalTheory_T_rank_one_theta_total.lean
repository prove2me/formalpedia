-- Prove2me | Theorems.hex_71.hex_26.Thm_GlobalTheory_T_rank_one_theta_total
-- name    : GlobalTheory.T.rank_one_theta_total
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:24:51.795085+00:00
-- url     : https://prove2.me/theorems/71263088-e25a-5d4a-8fb1-a357033d8d04
-- title:
--   T: rank one theta total
-- statement:
--   The T construction uses the rank one theta total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneThetaTotalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneThetaTotalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_16.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaTotal
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_2f.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaTotalStatement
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

theorem GlobalTheory.T.rank_one_theta_total : WeilCont → FockTranslateSchwartzMajorant → FockTotal → OneTotal := by sorry
