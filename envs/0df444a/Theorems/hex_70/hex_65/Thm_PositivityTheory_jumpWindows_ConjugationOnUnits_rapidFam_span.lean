-- Prove2me | Theorems.hex_70.hex_65.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_rapidFam_span
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.rapidFam_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:26:18.614637+00:00
-- url     : https://prove2.me/theorems/7065bf5e-6691-504c-84b7-816420226949
-- title:
--   Conjugation On Units: rapid Fam span
-- statement:
--   The Conjugation On Units construction uses the rapid Fam span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L137-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L137-L144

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
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {V : Type} [NormedAddCommGroup V]
variable {ρ} {𝒢 : Submodule ℂ (V → X)}

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.rapidFam_span {s : Set (V → X)} (h : ∀ G ∈ s, Good ρ (Submodule.span ℂ s) G) :
    RapidFam ρ (Submodule.span ℂ s) := by sorry
