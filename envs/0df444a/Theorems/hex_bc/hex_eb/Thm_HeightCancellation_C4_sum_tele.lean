-- Prove2me | Theorems.hex_bc.hex_eb.Thm_HeightCancellation_C4_sum_tele
-- name    : HeightCancellation.C4.sum_tele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:55:41.097132+00:00
-- url     : https://prove2.me/theorems/bceb60d5-4a09-5a1f-82f2-2ad846089156
-- title:
--   C4: sum tele
-- statement:
--   The C4 construction uses the sum tele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L132-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L132-L143

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeightCancellation HeightCancellation.C4
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB SquareStatements.Sing
open scoped ComplexOrder
variable {p q : ℕ}

theorem HeightCancellation.C4.sum_tele {N : ℕ} (f : ℕ → ℝ) (i : Fin N) :
    ∑ m ∈ Finset.Iic i, (f ((m : ℕ) + 1) - f m) = f (i + 1) - f 0 := by sorry
