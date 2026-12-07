-- Prove2me | Theorems.hex_aa.hex_9f.Thm_GlobalTheory_T_pair_embedding
-- name    : GlobalTheory.T.pair_embedding
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:24:25.150622+00:00
-- url     : https://prove2.me/theorems/aa9fa5b4-3685-5240-9348-6970e5d4639c
-- title:
--   T: pair embedding
-- statement:
--   The T construction uses the pair embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairEmbeddingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairEmbeddingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairEmbedding
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_06.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairEmbeddingStatement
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

theorem GlobalTheory.T.pair_embedding : GlobalTheory.CompanionTheory.EGlue.PairSlices → GlobalTheory.CompanionTheory.EGlue.PairStep₁ → GlobalTheory.CompanionTheory.EGlue.PairStep₂ → GlobalTheory.CompanionTheory.EGlue.PairEmb := by sorry
