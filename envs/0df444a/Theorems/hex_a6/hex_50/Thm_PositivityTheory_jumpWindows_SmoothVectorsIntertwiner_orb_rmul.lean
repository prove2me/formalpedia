-- Prove2me | Theorems.hex_a6.hex_50.Thm_PositivityTheory_jumpWindows_SmoothVectorsIntertwiner_orb_rmul
-- name    : PositivityTheory.jumpWindows.SmoothVectorsIntertwiner.orb_rmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:23.45161+00:00
-- url     : https://prove2.me/theorems/a650c62d-28fb-56a3-9f87-f2fa4cb3c7bd
-- title:
--   Smooth Vectors Intertwiner: orb rmul
-- statement:
--   The Smooth Vectors Intertwiner construction uses the orb rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorsIntertwiner.lean#L58-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorsIntertwiner.lean#L58-L70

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

theorem PositivityTheory.jumpWindows.SmoothVectorsIntertwiner.orb_rmul (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) (g : GL (Fin a) (ι → ℂ)) (v : X)
    (M : LieI ι a) : orb ρ (ρ g v) M = orb ρ v (rmulL g.val M) := by sorry
