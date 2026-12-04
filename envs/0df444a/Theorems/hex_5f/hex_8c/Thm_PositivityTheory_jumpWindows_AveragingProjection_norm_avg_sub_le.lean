-- Prove2me | Theorems.hex_5f.hex_8c.Thm_PositivityTheory_jumpWindows_AveragingProjection_norm_avg_sub_le
-- name    : PositivityTheory.jumpWindows.AveragingProjection.norm_avg_sub_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:22:21.837271+00:00
-- url     : https://prove2.me/theorems/5f8ca9e4-587f-52d8-b16e-4993143a21f1
-- title:
--   Averaging Projection: norm avg sub le
-- statement:
--   The Averaging Projection construction uses the norm avg sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/AveragingProjection.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/AveragingProjection.lean#L32-L47

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_d3.hex_97.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_AveragingProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.AveragingProjection
variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

theorem PositivityTheory.jumpWindows.AveragingProjection.norm_avg_sub_le (Γ : AddSubgroup G) {Φ Ψ : G → ℂ} (hΦ : Continuous Φ) (hΨ : Continuous Ψ) {B : ℝ}
    (bΦ : ∀ x, ‖Φ x‖ ≤ B) (bΨ : ∀ x, ‖Ψ x‖ ≤ B) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ x, ‖Φ x - Ψ x‖ ≤ C) :
    ‖avg Γ Φ - avg Γ Ψ‖ ≤ C := by sorry
