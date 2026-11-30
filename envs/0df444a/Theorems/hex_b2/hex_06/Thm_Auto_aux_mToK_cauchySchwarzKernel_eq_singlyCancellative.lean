-- Prove2me | Theorems.hex_b2.hex_06.Thm_Auto_aux_mToK_cauchySchwarzKernel_eq_singlyCancellative
-- name    : Auto.aux_mToK_cauchySchwarzKernel_eq_singlyCancellative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:34:02.361423+00:00
-- url     : https://prove2.me/theorems/b20633cf-9649-5486-a26d-b1df0e9dd0e5
-- title:
--   Auto: aux m To K cauchy Schwarz Kernel eq singly Cancellative
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It identifies the M-to-K image of the original
--   Cauchy--Schwarz kernel with the singly cancellative K-kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2695-L2709
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2695-L2709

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

theorem Auto.aux_mToK_cauchySchwarzKernel_eq_singlyCancellative
    (k J : ℕ) (hk : 1 ≤ k) (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) (i : Fin k) :
    mToK k hk (cauchySchwarzKernel rho phi i) =
      singlyCancellativeKernel k J (fun j => mToK k hk (rho j)) phi := by sorry
