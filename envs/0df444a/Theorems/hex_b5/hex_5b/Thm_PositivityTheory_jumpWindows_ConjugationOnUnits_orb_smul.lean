-- Prove2me | Theorems.hex_b5.hex_5b.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_orb_smul
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.orb_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:26:20.088211+00:00
-- url     : https://prove2.me/theorems/b55b8b20-7ef4-50f7-828b-6fb05e614042
-- title:
--   Conjugation On Units: orb smul
-- statement:
--   The Conjugation On Units construction uses the orb smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L66-L67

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
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X))

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.orb_smul (c : ℂ) (v : X) : orb ρ (c • v) = c • orb ρ v := by sorry
