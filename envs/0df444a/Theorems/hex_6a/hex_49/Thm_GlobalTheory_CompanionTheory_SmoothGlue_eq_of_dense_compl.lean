-- Prove2me | Theorems.hex_6a.hex_49.Thm_GlobalTheory_CompanionTheory_SmoothGlue_eq_of_dense_compl
-- name    : GlobalTheory.CompanionTheory.SmoothGlue.eq_of_dense_compl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:07:00.083931+00:00
-- url     : https://prove2.me/theorems/6a492e6b-6d93-4376-9ca9-481ea31edadf
-- title:
--   Smooth Glue: eq of dense compl
-- statement:
--   The Smooth Glue construction uses the eq of dense compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothExtensionAcrossClosedDense.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothExtensionAcrossClosedDense.lean#L27-L36

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_03.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothExtensionAcrossClosedDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothGlue

theorem GlobalTheory.CompanionTheory.SmoothGlue.eq_of_dense_compl {X : Type} [TopologicalSpace X] {B W : Set X} {f g : X → ℝ}
    (hD : Dense Bᶜ) (hW : IsOpen W) (hf : ∀ p ∈ W, ContinuousAt f p)
    (hg : ∀ p ∈ W, ContinuousAt g p) (hfg : ∀ y ∈ W, y ∉ B → f y = g y) :
    ∀ y ∈ W, f y = g y := by sorry
