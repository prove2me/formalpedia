-- Prove2me | Theorems.hex_92.hex_a5.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_hasFDerivAt_orb_mul
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.hasFDerivAt_orb_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:28:04.17926+00:00
-- url     : https://prove2.me/theorems/92a5c339-921c-5579-b600-89df35cb839e
-- title:
--   Conjugation On Units: has FDeriv At orb mul
-- statement:
--   The Conjugation On Units construction uses the has FDeriv At orb mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L193-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L193-L215

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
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
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ρ}

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.hasFDerivAt_orb_mul {w : X} {Dw : LieI ι a →L[ℝ] X} (hw : HasFDerivAt (orb ρ w) Dw (oneI ι a))
    {S T : LieI ι a} (hST : Matrix.of S * Matrix.of T = 1) :
    HasFDerivAt (fun M => orb ρ w (mulI M S))
      (((opI ρ S).restrictScalars ℝ).comp (Dw.comp (conjL T S))) (oneI ι a) := by sorry
