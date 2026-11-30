-- Prove2me | Theorems.hex_ba.hex_0c.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_contDiff_smul_of_on
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.contDiff_smul_of_on
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:49.017758+00:00
-- url     : https://prove2.me/theorems/ba0c4d85-6d78-5f6e-a550-d3a92192501d
-- title:
--   Conjugation On Units: cont Diff smul of on
-- statement:
--   The Conjugation On Units construction uses the cont Diff smul of on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L150-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L150-L159

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.contDiff_smul_of_on {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {O : Set V} (hO : IsOpen O) {η : V → ℂ} (hη : ContDiff ℝ ∞ η)
    (hηO : tsupport η ⊆ O) {f : V → E} (hf : ContDiffOn ℝ ∞ f O) : ContDiff ℝ ∞ (fun x => η x • f x) := by sorry
