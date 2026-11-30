-- Prove2me | Theorems.hex_c0.hex_11.Thm_Auto_aux_memW0_positivityExpandedKernel
-- name    : Auto.aux_memW0_positivityExpandedKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:21.06062+00:00
-- url     : https://prove2.me/theorems/c0116eab-91a5-446c-8b2d-5c7b8e5e40bb
-- title:
--   Auto: aux mem W0 positivity Expanded Kernel
-- statement:
--   The unintegrated positivity kernel belongs to `W₀`.  This is the tensor
--   product $\rho\otimes\phi\otimes\phi$ transported by the affine shear used
--   in the manuscript's positivity proof.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9266-L9300
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9266-L9300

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

theorem Auto.aux_memW0_positivityExpandedKernel (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) (i : Fin (k + 1)) :
    MemW0 (aux_positivityExpandedKernel k rho phi i) := by sorry
