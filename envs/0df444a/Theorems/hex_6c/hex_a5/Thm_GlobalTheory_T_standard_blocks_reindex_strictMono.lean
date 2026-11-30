-- Prove2me | Theorems.hex_6c.hex_a5.Thm_GlobalTheory_T_standard_blocks_reindex_strictMono
-- name    : GlobalTheory.T.standard_blocks_reindex_strictMono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:42:00.993171+00:00
-- url     : https://prove2.me/theorems/6ca5f3e6-1c20-53c6-8c8c-b58cf1ec305f
-- title:
--   T: standard blocks reindex strict Mono
-- statement:
--   The T construction uses the standard blocks reindex strict Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardBlocksReindexStrictMonoStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardBlocksReindexStrictMonoStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f6.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksReindexStrictMono
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_7d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DropHom
import Definitions.hex_27.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksReindexStrictMonoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.standard_blocks_reindex_strictMono : ∀ {r r' N : ℕ} (d : Fin r → ℕ) (hd : ∑ a, d a = N) (o : Fin r' → Fin r), StrictMono o → (∀ j, d j ≠ 0 → j ∈ Set.range o) → ∀ (hd' : ∑ a, d (o a) = N) (a : Fin r') (t : Fin (d (o a))), stdBlocks (fun a => d (o a)) hd' ⟨a, t⟩ = stdBlocks d hd ⟨o a, t⟩ := by sorry
