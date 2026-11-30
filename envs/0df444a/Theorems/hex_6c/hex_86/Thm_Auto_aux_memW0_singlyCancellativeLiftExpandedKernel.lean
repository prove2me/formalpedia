-- Prove2me | Theorems.hex_6c.hex_86.Thm_Auto_aux_memW0_singlyCancellativeLiftExpandedKernel
-- name    : Auto.aux_memW0_singlyCancellativeLiftExpandedKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:14.125997+00:00
-- url     : https://prove2.me/theorems/6c86b062-7686-57bc-92d7-2fe2fa10557f
-- title:
--   Auto: aux mem W0 singly Cancellative Lift Expanded Kernel
-- statement:
--   The unintegrated lifted summand is in `W₀`.  This is needed immediately to
--   justify Fubini before identifying the squared Cauchy--Schwarz term with the
--   lifted prism form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6000-L6040
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6000-L6040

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

theorem Auto.aux_memW0_singlyCancellativeLiftExpandedKernel (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (aux_singlyCancellativeLiftExpandedKernel k rho phi) := by sorry
