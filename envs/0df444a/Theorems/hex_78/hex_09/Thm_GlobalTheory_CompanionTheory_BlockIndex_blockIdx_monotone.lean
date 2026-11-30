-- Prove2me | Theorems.hex_78.hex_09.Thm_GlobalTheory_CompanionTheory_BlockIndex_blockIdx_monotone
-- name    : GlobalTheory.CompanionTheory.BlockIndex.blockIdx_monotone
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:32:04.619046+00:00
-- url     : https://prove2.me/theorems/7809fc23-6787-5cb4-bd7b-67ab066dc814
-- title:
--   Block Index: block Idx monotone
-- statement:
--   The Block Index construction uses the block Idx monotone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockIndexMonotone.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockIndexMonotone.lean#L33-L43

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIndexMonotone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BlockIndex

theorem GlobalTheory.CompanionTheory.BlockIndex.blockIdx_monotone : ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N), Monotone (Zl.JC.blockIdx d hd) := by sorry
