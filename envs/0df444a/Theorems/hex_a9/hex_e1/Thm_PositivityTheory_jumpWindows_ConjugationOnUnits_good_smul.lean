-- Prove2me | Theorems.hex_a9.hex_e1.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_good_smul
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.good_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:27:33.304149+00:00
-- url     : https://prove2.me/theorems/a9e1c1d6-3060-50e7-91b4-7bc3765cfbc3
-- title:
--   Conjugation On Units: good smul
-- statement:
--   The Conjugation On Units construction uses the good smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L124-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L124-L135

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

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.good_smul (c : ℂ) {G : V → X} (h : Good ρ 𝒢 G) : Good ρ 𝒢 (c • G) := by sorry
