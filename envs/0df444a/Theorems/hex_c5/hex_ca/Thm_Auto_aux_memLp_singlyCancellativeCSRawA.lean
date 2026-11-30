-- Prove2me | Theorems.hex_c5.hex_ca.Thm_Auto_aux_memLp_singlyCancellativeCSRawA
-- name    : Auto.aux_memLp_singlyCancellativeCSRawA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:30:28.145835+00:00
-- url     : https://prove2.me/theorems/c5ca37a3-9e99-5d24-89f0-56c363b31e8d
-- title:
--   Auto: aux mem Lp singly Cancellative CSRaw A
-- statement:
--   Auxiliary `L²` certificate for the A-factor in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It is used by
--   `singlyCancellativeCauchySchwarz_bound` after normalizing the ambient
--   dimension as `k + 1 + d`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6626-L6648
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6626-L6648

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

theorem Auto.aux_memLp_singlyCancellativeCSRawA
    (k d : ℕ) (hk : 1 ≤ k) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ) :
    MemLp (fun p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k =>
      Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) phi F p) 2 volume := by sorry
