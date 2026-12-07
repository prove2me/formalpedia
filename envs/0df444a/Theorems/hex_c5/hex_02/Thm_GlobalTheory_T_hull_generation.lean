-- Prove2me | Theorems.hex_c5.hex_02.Thm_GlobalTheory_T_hull_generation
-- name    : GlobalTheory.T.hull_generation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:00:03.274298+00:00
-- url     : https://prove2.me/theorems/c502471f-7477-5b73-a18f-d9d5129800ac
-- title:
--   T: hull generation
-- statement:
--   The T construction uses the hull generation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HullGenerationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HullGenerationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HullGeneration
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_5a.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HullGenerationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.EGlue
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hull_generation : GlobalTheory.CompanionTheory.EGlue.HullGen := by sorry
