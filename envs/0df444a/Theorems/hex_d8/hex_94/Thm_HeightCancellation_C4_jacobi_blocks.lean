-- Prove2me | Theorems.hex_d8.hex_94.Thm_HeightCancellation_C4_jacobi_blocks
-- name    : HeightCancellation.C4.jacobi_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:55:55.87155+00:00
-- url     : https://prove2.me/theorems/d89423ba-f5d6-5f80-8bfe-35b51a56dd8c
-- title:
--   C4: jacobi blocks
-- statement:
--   The C4 construction uses the jacobi blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L11-L20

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

theorem HeightCancellation.C4.jacobi_blocks {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A B : Matrix (m ⊕ n) (m ⊕ n) ℂ) (h : A * B = 1) : A.det * B.toBlocks₂₂.det = A.toBlocks₁₁.det := by sorry
