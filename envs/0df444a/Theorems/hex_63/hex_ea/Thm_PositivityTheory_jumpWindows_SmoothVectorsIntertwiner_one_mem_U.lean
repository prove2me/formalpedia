-- Prove2me | Theorems.hex_63.hex_ea.Thm_PositivityTheory_jumpWindows_SmoothVectorsIntertwiner_one_mem_U
-- name    : PositivityTheory.jumpWindows.SmoothVectorsIntertwiner.one_mem_U
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:19.923126+00:00
-- url     : https://prove2.me/theorems/63eafe06-6139-5a30-b526-bd0296180978
-- title:
--   Smooth Vectors Intertwiner: one mem U
-- statement:
--   The Smooth Vectors Intertwiner construction uses the one mem U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorsIntertwiner.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorsIntertwiner.lean#L55-L56

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_d2.hex_cc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_SmoothVectorsIntertwiner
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
open PositivityTheory.jumpWindows.SmoothVectorsIntertwiner
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
omit [Fintype ι]

theorem PositivityTheory.jumpWindows.SmoothVectorsIntertwiner.one_mem_U : oneI ι a ∈ {M : LieI ι a | IsUnit (Matrix.of M)} := by sorry
