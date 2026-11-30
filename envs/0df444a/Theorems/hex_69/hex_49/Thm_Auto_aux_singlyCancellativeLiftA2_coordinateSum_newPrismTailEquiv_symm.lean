-- Prove2me | Theorems.hex_69.hex_49.Thm_Auto_aux_singlyCancellativeLiftA2_coordinateSum_newPrismTailEquiv_symm
-- name    : Auto.aux_singlyCancellativeLiftA2_coordinateSum_newPrismTailEquiv_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:24.106838+00:00
-- url     : https://prove2.me/theorems/69497d66-619c-4555-8506-0db1779c90d8
-- title:
--   Auto: aux singly Cancellative Lift A2 coordinate Sum new Prism Tail Equiv symm
-- statement:
--   Auxiliary coordinate-sum rule for the inverse tail equivalence in Proposition
--   `Auto.singlyCancellativeKernel_memW0`, used in
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6312-L6319
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6312-L6319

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

theorem Auto.aux_singlyCancellativeLiftA2_coordinateSum_newPrismTailEquiv_symm
    (k d : ℕ) (x : RealVector (k + 1 + d - (k + 1) + 1)) :
    coordinateSum ((aux_singlyCancellativeLiftA2_newPrismTailEquiv k d).symm x) =
      coordinateSum x := by sorry
