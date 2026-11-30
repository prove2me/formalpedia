-- Prove2me | Theorems.hex_b3.hex_b6.Thm_PositivityTheory_jumpWindows_PositiveMatrixBlocks_posM_col
-- name    : PositivityTheory.jumpWindows.PositiveMatrixBlocks.posM_col
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:58:25.340647+00:00
-- url     : https://prove2.me/theorems/b3b6a0f6-bd92-5a98-b3bf-82d2227de8a4
-- title:
--   Positive Matrix Blocks: pos M col
-- statement:
--   The Positive Matrix Blocks construction uses the pos M col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/PositiveMatrixBlocks.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/PositiveMatrixBlocks.lean#L14-L33

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_f0.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_PositiveMatrixBlocks
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.PositiveMatrixBlocks
variable {R : Type} [CommRing R] {a : ℕ}

theorem PositivityTheory.jumpWindows.PositiveMatrixBlocks.posM_col (m : ℕ) (y : UnipotentBlockColumnIndex a m m → R) (i k : Fin a) :
    posM (Subtype.val : UnipotentBlockColumnIndex a m m → Fin a × Fin a) y i k =
      if hik : (i : ℕ) < m ∧ (k : ℕ) = m then y ⟨(i, k), hik.1, hik.2.ge, hik.2.le⟩ else 0 := by sorry
