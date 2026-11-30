-- Prove2me | Theorems.hex_ba.hex_c2.Thm_Auto_aux_integrable_doublyCancellativeCSRawPairing
-- name    : Auto.aux_integrable_doublyCancellativeCSRawPairing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:30:46.706837+00:00
-- url     : https://prove2.me/theorems/bac236bd-67ba-549a-a0f9-7b8299691593
-- title:
--   Auto: aux integrable doubly Cancellative CSRaw Pairing
-- statement:
--   Absolute integrability of the exact raw product in display `(`ncs1`)`:
--   the kernel factor, the first scalar bracket, and the second scalar bracket.
--   It is the Fubini certificate for the doubly-cancellative raw pairing.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8691-L8703
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8691-L8703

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

theorem Auto.aux_integrable_doublyCancellativeCSRawPairing (k : ℕ)
    (rho : KKernel (k + 1)) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    Integrable (fun p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) =>
      aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p *
        aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
          phi F p *
          aux_doublyCancellativeCSRawB k phi F p) := by sorry
