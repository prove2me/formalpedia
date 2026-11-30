-- Prove2me | Theorems.hex_59.hex_e4.Thm_ALCS_tendsto_Phi_zero
-- name    : ALCS.tendsto_Phi_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:04:14.026171+00:00
-- url     : https://prove2.me/theorems/59e4233c-e145-5a4e-aba3-1e3bc8b3b716
-- title:
--   ALCS: tendsto Phi zero
-- statement:
--   Step 1: for `p < ∞`, `Φ t u → 0` as `t → 0⁺`.
--   For `t ∈ [0, 1]`, `‖Φ_t u‖ = ‖Φ_t (u ⋄_t 0)‖ ≤ ‖Φ_1‖ ‖u‖_{L^p(0, t)}`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityFiniteP.lean#L40-L55
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityFiniteP.lean#L40-L55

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

theorem ALCS.tendsto_Phi_zero (hp : p ≠ ∞) (u : Lp U p muPlus) :
    Tendsto (fun t => S.Φ t u) (𝓝[≥] 0) (𝓝 0) := by sorry
