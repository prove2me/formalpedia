-- Prove2me | Theorems.hex_58.hex_78.Thm_Auto_aux_singlyCancellativeB2Original_eq_cubeForm
-- name    : Auto.aux_singlyCancellativeB2Original_eq_cubeForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:30.524953+00:00
-- url     : https://prove2.me/theorems/587890eb-7be4-4f7f-83a7-19f5b5fb3fb9
-- title:
--   Auto: aux singly Cancellative B2 Original eq cube Form
-- statement:
--   The literal-order B² integral is the cube Brascamp--Lieb form with the slice
--   kernel.  This is the B² identification in Proposition
--   `Auto.singlyCancellativeKernel_memW0`, formalized by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4622-L4661
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4622-L4661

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

theorem Auto.aux_singlyCancellativeB2Original_eq_cubeForm (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) (rho : KKernel k) (F : RealVector n → ℝ)
    (hInt : Integrable (aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le rho F)) :
    (∫ p : (RealVector k × RealVector k) × (ℝ × RealVector (n - k)),
      aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le rho F p) =
      cubeBrascampLiebForm n k hk hkn.le
        (aux_singlyCancellativeSliceKernel k rho) F := by sorry
