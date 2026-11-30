-- Prove2me | Theorems.hex_a5.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Giv_arg_C2_through_chart
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.arg_C2_through_chart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:24:09.148686+00:00
-- url     : https://prove2.me/theorems/a565d419-ace2-55af-bb7a-a47c0f717349
-- title:
--   Giv: arg C2 through chart
-- statement:
--   The Giv construction uses the arg C2 through chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedWeightTendstoC2.lean#L24-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedWeightTendstoC2.lean#L24-L213

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_25.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_NormIteratedFDerivCompLeOfIsOpen
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_27.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open Metric Set
open scoped ContDiff
open ReciprocityTheory.AnForm.A (Mollifier molli shrink regMax coordDiv limsupExt)
open GroundTheory.Heights₂.Heights.AnalyticLimit
open GroundTheory.Heights₂.Heights.Regular (RegChartData PotentialCharts)
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Giv.arg_C2_through_chart {D : ℕ} (ρ : Mollifier D) {O P L : Set (Fin D → ℂ)}
    (hO : IsOpen O) (hP : IsOpen P) (hL : IsCompact L) (hLO : L ⊆ O)
    {T : (Fin D → ℂ) → Fin D → ℂ} (hTO : ContDiffOn ℝ ∞ T O) (hTP : MapsTo T O P)
    {u f g H : (Fin D → ℂ) → ℝ} (hu : ContDiffOn ℝ ∞ u P)
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (hH : ContDiffOn ℝ ∞ H O)
    (hfeq : ∀ y ∈ O, f y = u (T y) - g y)
    {w : ℝ → (Fin D → ℂ) → ℝ}
    (hw : ∀ Q ⊆ P, IsCompact Q → ∀ᶠ t in 𝓝[>] (0 : ℝ), EqOn (w t) u Q)
    {e : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (het : ∀ t, 0 < t → t ≤ e t) :
    ∃ U : Set (Fin D → ℂ), IsOpen U ∧ L ⊆ U ∧ ContDiffOn ℝ 2 f U ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ),
        ContDiffOn ℝ 2 (fun y => molli ρ t (w t) (T y) - g y + 4 * e t * H y) U) ∧
      TendstoC2On (fun t y => molli ρ t (w t) (T y) - g y + 4 * e t * H y) f L ∧
      ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ L,
        ‖fderiv ℝ (fun y' => molli ρ t (w t) (T y') - g y' + 4 * e t * H y') y - fderiv ℝ f y‖ ≤
          M * (t + e t) := by sorry
