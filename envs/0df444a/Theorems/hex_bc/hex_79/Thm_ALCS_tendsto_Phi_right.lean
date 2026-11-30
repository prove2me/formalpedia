-- Prove2me | Theorems.hex_bc.hex_79.Thm_ALCS_tendsto_Phi_right
-- name    : ALCS.tendsto_Phi_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:52.010344+00:00
-- url     : https://prove2.me/theorems/bc792dd4-9b1a-52ab-a125-9fa0292c41e7
-- title:
--   ALCS: tendsto Phi right
-- statement:
--   Step 2 (right continuity): for `p < ∞` and `τ ≥ 0`, `Φ (τ + h) u → Φ τ u` as `h → 0⁺`,
--   since `Φ (τ + h) u = T h (Φ τ u) + Φ h u(τ + ·)`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityFiniteP.lean#L59-L68
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityFiniteP.lean#L59-L68

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_64.hex_b7.Def_ALCS_ContinuityFiniteP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ALCS 𝕜 X U p)

theorem ALCS.tendsto_Phi_right (hp : p ≠ ∞) (u : Lp U p muPlus) (τ : ℝ) (hτ : 0 ≤ τ) :
    Tendsto (fun h => S.Φ (τ + h) u) (𝓝[≥] 0) (𝓝 (S.Φ τ u)) := by sorry
