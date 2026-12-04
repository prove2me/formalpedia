-- Prove2me | Theorems.hex_7d.hex_1b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__SncBlowup_not_subset_of_dense_compl_21289ebcf42c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__SncBlowup_not_subset_of_dense_compl_21289ebcf42c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:47:13.787422+00:00
-- url     : https://prove2.me/theorems/7d1bb20a-67f7-5c62-b7a9-c7d846b893f1
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Snc Blowup not subset of dense compl 21289ebcf42c: P2 M Global Theory Companion Theory Hypotheses  Snc Blowup not subset of dense compl 21289ebcf42c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Snc Blowup not subset of dense compl 21289ebcf42c construction uses the P2 M Global Theory Companion Theory Hypotheses  Snc Blowup not subset of dense compl 21289ebcf42c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Geometry₂/NotSubsetOfDenseCompl.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Geometry₂/NotSubsetOfDenseCompl.lean#L70-L74

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_50.hex_aa.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsEmptyOfEffCartierBot_aede151d28a98fb7
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂
open SncBlowup
open GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__SncBlowup_not_subset_of_dense_compl_21289ebcf42c {X : Type*} [TopologicalSpace X] [NoetherianSpace X] {T : Set X}
    (hT : Dense Tᶜ) : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ T := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«SncBlowup».«not_subset_of_dense_compl» := P2M_GlobalTheory_CompanionTheory_Hypotheses__SncBlowup_not_subset_of_dense_compl_21289ebcf42c
