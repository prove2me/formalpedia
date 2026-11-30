-- Prove2me | Theorems.hex_b6.hex_57.Thm_Auto_aux_mToK_cauchySchwarzLift_succ
-- name    : Auto.aux_mToK_cauchySchwarzLift_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:00:46.224472+00:00
-- url     : https://prove2.me/theorems/b657dbff-3b64-4bbc-bea8-4170dc1d3a52
-- title:
--   Auto: aux m To K cauchy Schwarz Lift succ
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It identifies the M-to-K image of the
--   Cauchy--Schwarz lift in successor dimension.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2716-L2752
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2716-L2752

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

theorem Auto.aux_mToK_cauchySchwarzLift_succ
    (d J : ℕ) (rho : Fin J → MKernel (d + 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    mToK (d + 1 + 1) (by omega) (cauchySchwarzLift rho phi) =
      singlyCancellativeLift (d + 1) J
        (fun j => mToK (d + 1) (by omega) (fun y => |rho j y|)) phi := by sorry
