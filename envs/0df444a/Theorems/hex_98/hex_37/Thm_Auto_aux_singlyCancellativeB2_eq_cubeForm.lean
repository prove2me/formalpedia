-- Prove2me | Theorems.hex_98.hex_37.Thm_Auto_aux_singlyCancellativeB2_eq_cubeForm
-- name    : Auto.aux_singlyCancellativeB2_eq_cubeForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:22:11.254864+00:00
-- url     : https://prove2.me/theorems/9837dba1-d7e7-5c69-95c0-0b18aba43b4b
-- title:
--   Auto: aux singly Cancellative B2 eq cube Form
-- statement:
--   The reordered B² integral is the cube Brascamp--Lieb form with the slice
--   kernel.  The integrability hypothesis is precisely what permits the Fubini
--   step in Proposition `Auto.singlyCancellativeKernel_memW0`, formalized by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4371-L4438
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4371-L4438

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

theorem Auto.aux_singlyCancellativeB2_eq_cubeForm (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) (rho : KKernel k) (F : RealVector n → ℝ)
    (hInt : Integrable (aux_singlyCancellativeB2Integrand n k hk hkn.le rho F)) :
    (∫ p : ((RealVector k × RealVector k) × RealVector (n - k)) × ℝ,
      aux_singlyCancellativeB2Integrand n k hk hkn.le rho F p) =
      cubeBrascampLiebForm n k hk hkn.le
        (aux_singlyCancellativeSliceKernel k rho) F := by sorry
