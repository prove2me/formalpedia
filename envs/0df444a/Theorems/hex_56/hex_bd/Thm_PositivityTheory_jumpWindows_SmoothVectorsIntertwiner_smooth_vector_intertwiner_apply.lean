-- Prove2me | Theorems.hex_56.hex_bd.Thm_PositivityTheory_jumpWindows_SmoothVectorsIntertwiner_smooth_vector_intertwiner_apply
-- name    : PositivityTheory.jumpWindows.SmoothVectorsIntertwiner.smooth_vector_intertwiner_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:26.701136+00:00
-- url     : https://prove2.me/theorems/56bd4161-77da-5d10-b746-b719936c20cf
-- title:
--   Smooth Vectors Intertwiner: smooth vector intertwiner apply
-- statement:
--   The Smooth Vectors Intertwiner construction uses the smooth vector intertwiner apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorsIntertwiner.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorsIntertwiner.lean#L98-L102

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

theorem PositivityTheory.jumpWindows.SmoothVectorsIntertwiner.smooth_vector_intertwiner_apply (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) (T : X →L[ℂ] X)
    (hT : ∀ g x, T (ρ g x) = ρ g (T x)) (v : X) (hv : SmV ρ v) : SmV ρ (T v) := by sorry
