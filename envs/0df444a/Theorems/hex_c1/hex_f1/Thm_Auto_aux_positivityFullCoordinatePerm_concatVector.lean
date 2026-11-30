-- Prove2me | Theorems.hex_c1.hex_f1.Thm_Auto_aux_positivityFullCoordinatePerm_concatVector
-- name    : Auto.aux_positivityFullCoordinatePerm_concatVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:38.905154+00:00
-- url     : https://prove2.me/theorems/c1f1354a-349b-53a9-a689-87d9e2c16068
-- title:
--   Auto: aux positivity Full Coordinate Perm concat Vector
-- statement:
--   Auxiliary compatibility of the ambient positivity permutation with the
--   head--tail coordinate concatenation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9526-L9545
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9526-L9545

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

theorem Auto.aux_positivityFullCoordinatePerm_concatVector (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (c : RealVector (k + 1))
    (t : RealVector (n - (k + 1))) :
    aux_positivityFullCoordinatePerm n k hkn i (concatVector n (k + 1) hkn c t) =
      concatVector n (k + 1) hkn (aux_positivityCoordinatePerm k i c) t := by sorry
