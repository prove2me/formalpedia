-- Prove2me | Theorems.hex_c3.hex_10.Thm_HeightCancellation_C4_minor_om
-- name    : HeightCancellation.C4.minor_om
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:55:41.697338+00:00
-- url     : https://prove2.me/theorems/c3109afb-2e9f-50db-bcb5-7defc7ad399c
-- title:
--   C4: minor om
-- statement:
--   The C4 construction uses the minor om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L96-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L96-L108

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

theorem HeightCancellation.C4.minor_om (Γ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) (i : Fin (p + q)) (hi : ¬ (i : ℕ) + 1 ≤ p) :
    (minorIJ Γ (stepCols (p + q) p i) (stepCols (p + q) p i)).re = leadMinor (omBlock Γ) (i + 1 - p) := by sorry
