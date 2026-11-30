-- Prove2me | Theorems.hex_ce.hex_e0.Thm_ALCS_continuousOn_Phi
-- name    : ALCS.continuousOn_Phi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:21.030878+00:00
-- url     : https://prove2.me/theorems/cee0b4b6-6828-542d-8ada-fce3e0b6693c
-- title:
--   ALCS: continuous On Phi
-- statement:
--   **Corollary 1.6** (`cor:p-infty-solution-continuous`). Let `X`, `U` be real or complex
--   Banach spaces and `S = (𝕋, Φ)` an abstract linear control system with `p = ∞`. For every
--   input `u ∈ L^∞(ℝ₊; U)`, the map `t ↦ Φ t u` is continuous on `ℝ₊ = [0, ∞)`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityLinfty.lean#L57-L114
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityLinfty.lean#L57-L114

module
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Definitions.hex_dd.hex_f7.Def_ALCS_ContinuityLinfty
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS

theorem ALCS.continuousOn_Phi [CompleteSpace X] [CompleteSpace U] (S : ALCS 𝕜 X U ∞)
    (u : Lp U ∞ muPlus) :
    ContinuousOn (fun t => S.Φ t u) (Set.Ici 0) := by sorry
