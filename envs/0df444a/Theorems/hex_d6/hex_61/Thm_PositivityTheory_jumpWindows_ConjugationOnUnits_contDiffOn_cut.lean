-- Prove2me | Theorems.hex_d6.hex_61.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_contDiffOn_cut
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.contDiffOn_cut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:46.799135+00:00
-- url     : https://prove2.me/theorems/d661f6e0-4133-543f-b78a-15d6a00840a1
-- title:
--   Conjugation On Units: cont Diff On cut
-- statement:
--   The Conjugation On Units construction uses the cont Diff On cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L164-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L164-L190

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

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.contDiffOn_cut {O : Set V} (hO : IsOpen O) {η : V → ℂ} (hη : ContDiff ℝ ∞ η)
    (hηO : tsupport η ⊆ O) {σ : V → LieI ι a} (hσ : ContDiffOn ℝ ∞ σ O)
    (hσu : ∀ x ∈ O, IsUnit (Matrix.of (σ x))) {w : X} (hw : SmV ρ w) :
    ContDiffOn ℝ ∞ (fun q : LieI ι a × V => η q.2 • orb ρ w (mulI q.1 (σ q.2)))
      ({M | IsUnit (Matrix.of M)} ×ˢ Set.univ) := by sorry
