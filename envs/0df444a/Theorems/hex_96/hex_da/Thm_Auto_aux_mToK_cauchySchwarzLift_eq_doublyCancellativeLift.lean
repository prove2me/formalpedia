-- Prove2me | Theorems.hex_96.hex_da.Thm_Auto_aux_mToK_cauchySchwarzLift_eq_doublyCancellativeLift
-- name    : Auto.aux_mToK_cauchySchwarzLift_eq_doublyCancellativeLift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:01:45.572137+00:00
-- url     : https://prove2.me/theorems/96da1d98-9d67-50c3-88e2-c1f27c6a425c
-- title:
--   Auto: aux m To K cauchy Schwarz Lift eq doubly Cancellative Lift
-- statement:
--   Auxiliary for Proposition `Auto.doublyCauchySchwarzKernel_memW0`,
--    formalized as
--   `cauchySchwarzAtNMinusOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3177-L3192
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3177-L3192

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_mToK_cauchySchwarzLift_eq_doublyCancellativeLift
    (k J : ℕ) (hk : 1 ≤ k) (rho : Fin J → MKernel k)
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j)) :
    mToK (k + 1) (by omega) (cauchySchwarzLift rho phi) =
      doublyCancellativeLift (k + 1) J (by omega)
        (fun j => mToK k hk (fun y => |rho j y|)) phi := by sorry
