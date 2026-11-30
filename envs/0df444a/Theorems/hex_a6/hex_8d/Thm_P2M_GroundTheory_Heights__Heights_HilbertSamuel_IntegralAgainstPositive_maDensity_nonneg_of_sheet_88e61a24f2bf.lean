-- Prove2me | Theorems.hex_a6.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_maDensity_nonneg_of_sheet_88e61a24f2bf
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_maDensity_nonneg_of_sheet_88e61a24f2bf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:38.811653+00:00
-- url     : https://prove2.me/theorems/a68d15c8-2978-5589-830e-756e01f105ae
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive ma Density nonneg of sheet 88e61a24f2bf: P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive ma De
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive ma Density nonneg of sheet 88e61a24f2bf construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive ma Density nonneg of sheet 88e61a24f2bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralAgainstPositive.lean#L50-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralAgainstPositive.lean#L50-L70

import Mathlib
import Definitions.hex_9b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntegralAgainstPositive
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralAgainstPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralAgainstPositive
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_maDensity_nonneg_of_sheet_88e61a24f2bf {P0 P : Ideal (MRing ι)} (hP0 : P0 ≤ P) {e : ℕ}
    {L : Fin e → HermLine ι} (hsp : ∀ j, IsSemipositiveRel P0 P (L j))
    {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} {y : Fin e → ℂ}
    {w : ((k : K) → ι k) → ℂ} {γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ} (h : IsSheet P Ψ y w γ) :
    0 ≤ maDensity (fun j y' => Real.log ((L j).h (γ y'))) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IntegralAgainstPositive».«maDensity_nonneg_of_sheet» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_maDensity_nonneg_of_sheet_88e61a24f2bf
