-- Prove2me | Theorems.hex_bd.hex_1f.Thm_CoverDenseAlt_exists_points_bounded_line_heights
-- name    : CoverDenseAlt.exists_points_bounded_line_heights
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:56:49.086831+00:00
-- url     : https://prove2.me/theorems/bd1f675f-8efb-5436-9a7c-ce5339586135
-- title:
--   Cover Dense Alt: exists points bounded line heights
-- statement:
--   The Cover Dense Alt construction uses the exists points bounded line heights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsBoundedLineHeights.lean#L115-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsBoundedLineHeights.lean#L115-L149

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Definitions.hex_db.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt.Dense0 GroundTheory.Heights₂.Heights

theorem CoverDenseAlt.exists_points_bounded_line_heights : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (d : ℕ), IsArithVar P d → ∀ (J : Type) [Fintype J] (A : J → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι), (∀ j, IsSmoothHerm (A j)) → ∃ C : ℝ, ∀ f : MRing ι, (∃ a, IsMultiHomog f a) → f ∉ P → ∃ (L : Type) (_ : Field L) (_ : NumberField L), ∃ w ∈ ptsOver L P, aeval w f ≠ 0 ∧ ∀ j, |lineHt (A j) L w| ≤ C := by sorry
