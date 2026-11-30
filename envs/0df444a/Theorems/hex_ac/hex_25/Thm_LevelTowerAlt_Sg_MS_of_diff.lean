-- Prove2me | Theorems.hex_ac.hex_25.Thm_LevelTowerAlt_Sg_MS_of_diff
-- name    : LevelTowerAlt.Sg.MS.of_diff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:53:04.022733+00:00
-- url     : https://prove2.me/theorems/ac25a892-ce71-5cc3-9409-8ad80c054bfd
-- title:
--   MS: of diff
-- statement:
--   The MS construction uses the of diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L142-L144

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {n : ℕ} {U : Set (Fin n → ℂ)} {l m : Type}

theorem LevelTowerAlt.Sg.MS.of_diff (hU : IsOpen U) {A : (Fin n → ℂ) → Matrix l m ℂ}
    (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) U) : MS ℂ U A := by sorry
