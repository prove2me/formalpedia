-- Prove2me | Theorems.hex_53.hex_f6.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_fderiv_orb
-- name    : PositivityTheory.jumpWindows.LieAlgebraAction.fderiv_orb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:22.65514+00:00
-- url     : https://prove2.me/theorems/53f6a794-6eb1-5063-897d-8a5fa4a05e9a
-- title:
--   Lie Algebra Action: fderiv orb
-- statement:
--   The Lie Algebra Action construction uses the fderiv orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LieAlgebraAction.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LieAlgebraAction.lean#L105-L118

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_db.hex_66.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LieAlgebraAction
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
open PositivityTheory.jumpWindows.LieAlgebraAction
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem PositivityTheory.jumpWindows.LieAlgebraAction.fderiv_orb (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {v : X} {D : LieI ι a →L[ℝ] X}
    (hD : HasFDerivAt (orb ρ v) D (oneI ι a)) {M : LieI ι a} (hM : IsUnit (Matrix.of M))
    {κ : Type} [Fintype κ] (b : Module.Basis κ ℝ (LieI ι a)) :
    fderiv ℝ (orb ρ v) M = ∑ i, ((LinearMap.toContinuousLinearMap (b.coord i)).comp
      (Ring.inverse (lm M))).smulRight (orb ρ (D (b i)) M) := by sorry
