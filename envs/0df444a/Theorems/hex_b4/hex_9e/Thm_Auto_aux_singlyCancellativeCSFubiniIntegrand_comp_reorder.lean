-- Prove2me | Theorems.hex_b4.hex_9e.Thm_Auto_aux_singlyCancellativeCSFubiniIntegrand_comp_reorder
-- name    : Auto.aux_singlyCancellativeCSFubiniIntegrand_comp_reorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:35.499418+00:00
-- url     : https://prove2.me/theorems/b49ea230-bc61-57db-95a4-411ca70419b0
-- title:
--   Auto: aux singly Cancellative CSFubini Integrand comp reorder
-- statement:
--   Pointwise compatibility of the Fubini reassociation with the raw base
--   integrand in Proposition `Auto.singlyCancellativeKernel_memW0`.  It is
--   used by `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3994-L4007
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3994-L4007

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

theorem Auto.aux_singlyCancellativeCSFubiniIntegrand_comp_reorder (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_singlyCancellativeCSFubiniIntegrand n k hk hkn rho phi F ∘
      aux_singlyCancellativeCSFubiniReorder n k =
        aux_singlyCancellativeBaseIntegrand n k hk hkn rho phi F := by sorry
