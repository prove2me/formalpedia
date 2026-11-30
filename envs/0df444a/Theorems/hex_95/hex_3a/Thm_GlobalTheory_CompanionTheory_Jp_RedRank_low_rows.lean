-- Prove2me | Theorems.hex_95.hex_3a.Thm_GlobalTheory_CompanionTheory_Jp_RedRank_low_rows
-- name    : GlobalTheory.CompanionTheory.Jp.RedRank.low_rows
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:54:14.986166+00:00
-- url     : https://prove2.me/theorems/953a2c95-2659-57d4-be15-7004dcc1eab5
-- title:
--   Red Rank: low rows
-- statement:
--   The Red Rank construction uses the low rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionCorankEqRankLowerLeft.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionCorankEqRankLowerLeft.lean#L57-L64

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_d0.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionCorankEqRankLowerLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.RedRank

theorem GlobalTheory.CompanionTheory.Jp.RedRank.low_rows {R : Type} [CommRing R] {n : ℕ} (g : GL (Ix n) R) :
    lowerLeftBlock g * (g⁻¹).1.toBlocks₁₂ + dBlk g * (g⁻¹).1.toBlocks₂₂ = 1 := by sorry
