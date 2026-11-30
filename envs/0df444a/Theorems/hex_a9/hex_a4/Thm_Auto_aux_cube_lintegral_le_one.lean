-- Prove2me | Theorems.hex_a9.hex_a4.Thm_Auto_aux_cube_lintegral_le_one
-- name    : Auto.aux_cube_lintegral_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:04.748148+00:00
-- url     : https://prove2.me/theorems/a9a4387d-0e00-4d34-a39f-f6aeffc661fa
-- title:
--   Auto: aux cube lintegral le one
-- statement:
--   Auxiliary normalized cube estimate.  This is the Hölder calculation in the
--   proof of the cube Brascamp--Lieb inequality, after the cube corners have
--   been expressed as the translated maps `cubeShift`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2267-L2341
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2267-L2341

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_cube_lintegral_le_one (n k : ℕ) (hkn : k ≤ n)
    (F : RealVector n → ℝ) (hF : MemW0 F)
    (hFnorm : eLpNorm F ((2 ^ (k + min (n - k) 1) : ℕ) : ℝ≥0∞) volume = 1)
    (u : RealVector k) :
    ∫⁻ z : RealVector n,
      ‖(∏ h : Fin k → Fin 2, F (cubeShift n k hkn h u z)) ^
        (2 ^ min (n - k) 1)‖ₑ ∂volume ≤ 1 := by sorry
