-- Prove2me | Theorems.hex_72.hex_52.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_maDensity_logDiv_nonneg_of_sheet_2c1e805e23c5
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_maDensity_logDiv_nonneg_of_sheet_2c1e805e23c5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:37:50.730163+00:00
-- url     : https://prove2.me/theorems/7252e4c7-72c1-5b16-8841-da0b986f00c9
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free ma Density log Div nonneg of sheet 2c1e805e23c5: P2 M Ground Theory Heights  Heights Lower Bound Free ma Density log Div nonneg of sheet 2c1e805e23
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free ma Density log Div nonneg of sheet 2c1e805e23c5 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free ma Density log Div nonneg of sheet 2c1e805e23c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPtsMonoSemipos.lean#L13-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPtsMonoSemipos.lean#L13-L43

import Mathlib
import Definitions.hex_0b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsMonoSemipos
import Definitions.hex_1c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralAgainstPositive
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_3b.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPtsMonoSemipos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_maDensity_logDiv_nonneg_of_sheet_2c1e805e23c5 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P : Ideal (MRing ι)} {L : HermLine ι} (hsp : IsSemipositiveH P L) {r : ℝ} (hr : 0 < r) {e : ℕ}
    {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} {y : Fin e → ℂ}
    {w : ((k : K) → ι k) → ℂ} {γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ} (h : IsSheet P Ψ y w γ) :
    0 ≤ maDensity (fun (_ : Fin e) y' => Real.log (L.h (γ y')) / r) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«maDensity_logDiv_nonneg_of_sheet» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_maDensity_logDiv_nonneg_of_sheet_2c1e805e23c5
