-- Prove2me | Theorems.hex_7f.hex_d0.Thm_Auto_aux_doublyCancellativeCSRawR_swap
-- name    : Auto.aux_doublyCancellativeCSRawR_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:00:57.257593+00:00
-- url     : https://prove2.me/theorems/7fd0d296-2aeb-57a2-8fb6-19c44b365b6c
-- title:
--   Auto: aux doubly Cancellative CSRaw R swap
-- statement:
--   Auxiliary invariance of the raw kernel factor under the pairing swap.  It is
--   used in the B-square and `MemLp` transports to the singly-cancellative
--   A-factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7862-L7875
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7862-L7875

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

theorem Auto.aux_doublyCancellativeCSRawR_swap (k : ℕ) (rho : KKernel (k + 1))
    (p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)) :
    aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho
      (aux_doublyCancellativeCSPairingSwap k p) =
      aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p := by sorry
