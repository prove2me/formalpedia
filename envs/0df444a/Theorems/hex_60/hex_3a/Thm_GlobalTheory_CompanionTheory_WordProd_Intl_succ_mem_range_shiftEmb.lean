-- Prove2me | Theorems.hex_60.hex_3a.Thm_GlobalTheory_CompanionTheory_WordProd_Intl_succ_mem_range_shiftEmb
-- name    : GlobalTheory.CompanionTheory.WordProd.Intl.succ_mem_range_shiftEmb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:09:43.699152+00:00
-- url     : https://prove2.me/theorems/603ac84a-6d41-5ba3-9a53-9160f921dd3f
-- title:
--   Intl: succ mem range shift Emb
-- statement:
--   The Intl construction uses the succ mem range shift Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterleavingTwoColourEmbedding.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterleavingTwoColourEmbedding.lean#L57-L64

import Mathlib
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_ac.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterleavingTwoColourEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordProd GlobalTheory.CompanionTheory.WordProd.Intl

theorem GlobalTheory.CompanionTheory.WordProd.Intl.succ_mem_range_shiftEmb {m k : ℕ} (σ : Fin m ↪o Fin k) (j : Fin k) :
    j.succ ∈ Set.range (shiftEmb σ) ↔ j ∈ Set.range σ := by sorry
