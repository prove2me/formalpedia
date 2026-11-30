-- Prove2me | Theorems.hex_4d.hex_6e.Thm_Auto_aux_prismCoordinates_product_eq
-- name    : Auto.aux_prismCoordinates_product_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:09.695936+00:00
-- url     : https://prove2.me/theorems/4d6e6b5b-6764-5e55-a8c0-10768cba1e68
-- title:
--   Auto: aux prism Coordinates product eq
-- statement:
--   The prism-factor product becomes the product over the affine pullbacks.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1946-L1962
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1946-L1962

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

theorem Auto.aux_prismCoordinates_product_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (F : Fin n → RealVector n → ℝ) (u : RealVector k) (s : ℝ) (z : RealVector n) :
    (∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
      ‖F (prismIndex hk hkn i)
        (prismPoint hk hkn (aux_prismCoordinates n k hkn (u, (s, z))).1
          (aux_prismCoordinates n k hkn (u, (s, z))).2 h i)‖ₑ) =
      ∏ hi : (Fin k → Fin 2) × Fin (n - k + 1),
        ‖F (prismIndex hk hkn hi.2)
          (aux_prismPullback n k hkn hi.1 hi.2 u s z)‖ₑ := by sorry
