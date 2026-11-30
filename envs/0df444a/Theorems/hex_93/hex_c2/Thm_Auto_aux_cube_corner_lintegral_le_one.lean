-- Prove2me | Theorems.hex_93.hex_c2.Thm_Auto_aux_cube_corner_lintegral_le_one
-- name    : Auto.aux_cube_corner_lintegral_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:09.164134+00:00
-- url     : https://prove2.me/theorems/93c27b43-6e38-4e8a-a9bf-b249822ca504
-- title:
--   Auto: aux cube corner lintegral le one
-- statement:
--   Auxiliary change-of-variables form of the normalized cube estimate.  It
--   packages the substitution $(y^0,u,x) \mapsto (y^0,y^0+u,x)$ together with the
--   coordinate concatenation, so the outer kernel integration can use the
--   pointwise cube bound.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2349-L2395
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2349-L2395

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

theorem Auto.aux_cube_corner_lintegral_le_one (n k : ℕ) (hkn : k ≤ n)
    (F : RealVector n → ℝ) (hF : MemW0 F)
    (hFnorm : eLpNorm F ((2 ^ (k + min (n - k) 1) : ℕ) : ℝ≥0∞) volume = 1)
    (u : RealVector k) :
    ∫⁻ y : RealVector k, ∫⁻ x : RealVector (n - k),
      ‖(∏ h : Fin k → Fin 2,
        F (concatVector n k hkn (cubeCorner (y, y + u) h) x)) ^
        (2 ^ min (n - k) 1)‖ₑ ∂volume ∂volume ≤ 1 := by sorry
