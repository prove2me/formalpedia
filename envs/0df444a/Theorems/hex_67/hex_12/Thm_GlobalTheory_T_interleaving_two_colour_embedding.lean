-- Prove2me | Theorems.hex_67.hex_12.Thm_GlobalTheory_T_interleaving_two_colour_embedding
-- name    : GlobalTheory.T.interleaving_two_colour_embedding
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:23:39.395997+00:00
-- url     : https://prove2.me/theorems/6712de07-e723-5dfd-9be6-9fdbff322f1d
-- title:
--   T: interleaving two colour embedding
-- statement:
--   The T construction uses the interleaving two colour embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterleavingTwoColourEmbeddingStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterleavingTwoColourEmbeddingStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ac.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterleavingTwoColourEmbedding
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_a5.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterleavingTwoColourEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.interleaving_two_colour_embedding : ∀ {T : Type 1} {u v w : List T}, Zc.Comb.Interleave u v w → ∃ (r : Fin w.length → Fin 2) (σ₀ : Fin u.length ↪o Fin w.length) (σ₁ : Fin v.length ↪o Fin w.length), (∀ j, r j = 0 ↔ j ∈ Set.range σ₀) ∧ (∀ j, r j = 1 ↔ j ∈ Set.range σ₁) ∧ (∀ a, w.get (σ₀ a) = u.get a) ∧ (∀ a, w.get (σ₁ a) = v.get a) := by sorry
