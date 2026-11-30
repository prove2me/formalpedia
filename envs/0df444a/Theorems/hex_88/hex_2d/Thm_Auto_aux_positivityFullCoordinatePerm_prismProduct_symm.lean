-- Prove2me | Theorems.hex_88.hex_2d.Thm_Auto_aux_positivityFullCoordinatePerm_prismProduct_symm
-- name    : Auto.aux_positivityFullCoordinatePerm_prismProduct_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:46.116103+00:00
-- url     : https://prove2.me/theorems/882dd067-05dd-5e04-8f20-4697dde49287
-- title:
--   Auto: aux positivity Full Coordinate Perm prism Product symm
-- statement:
--   Auxiliary inverse form of the prism-product transport.  This is the exact
--   identity used in the prism-form change of variables below.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9629-L9647
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9629-L9647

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

theorem Auto.aux_positivityFullCoordinatePerm_prismProduct_symm (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (F : Fin n → RealVector n → ℝ)
    (y : RealVector (k + 1) × RealVector (k + 1))
    (x : RealVector (n - (k + 1) + 1)) :
    (∏ h : Fin (k + 1) → Fin 2,
      ∏ j : Fin (n - (k + 1) + 1),
        F (prismIndex (by omega) hkn j)
          ((aux_positivityFullCoordinatePerm n k hkn i).symm
            (prismPoint (by omega) hkn
              (aux_positivityCoordinatePerm k i y.1,
                aux_positivityCoordinatePerm k i y.2) x h j))) =
      ∏ h : Fin (k + 1) → Fin 2,
        ∏ j : Fin (n - (k + 1) + 1),
          F (prismIndex (by omega) hkn j)
            (prismPoint (by omega) hkn y x h j) := by sorry
