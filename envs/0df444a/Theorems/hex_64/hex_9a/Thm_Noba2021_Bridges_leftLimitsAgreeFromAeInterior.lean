-- Prove2me | Theorems.hex_64.hex_9a.Thm_Noba2021_Bridges_leftLimitsAgreeFromAeInterior
-- name    : Noba2021.Bridges.leftLimitsAgreeFromAeInterior
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:36.206062+00:00
-- url     : https://prove2.me/theorems/649a1f40-ac0a-50f4-84c0-5a40203e73b0
-- title:
--   Uniqueness of left limits for almost-everywhere equal densities
-- statement:
--   Two densities agreeing on almost every interior point have the same finite left boundary limit whenever both limits exist.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.leftLimitsAgreeFromAeInterior (l a u v : ℝ) (hla : l<a) (f g : ℝ → ℝ)
    (hAE : f =ᵐ[volume.restrict (Ioo l a)] g)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) :
    u=v := by sorry
