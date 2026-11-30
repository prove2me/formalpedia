-- Prove2me | Theorems.hex_9a.hex_45.Thm_Auto_aux_singlyCancellativeLiftA2_rawToTarget_apply
-- name    : Auto.aux_singlyCancellativeLiftA2_rawToTarget_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:14.652136+00:00
-- url     : https://prove2.me/theorems/9a4569fb-1638-5bdf-b69e-ca9962f03023
-- title:
--   Auto: aux singly Cancellative Lift A2 raw To Target apply
-- statement:
--   Auxiliary evaluation rule for the raw-to-target map in Proposition
--   `Auto.singlyCancellativeKernel_memW0`, used in the proof of
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6300-L6305
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6300-L6305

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

theorem Auto.aux_singlyCancellativeLiftA2_rawToTarget_apply (k d : ℕ)
    (u : RealVector (k + 1)) (s q : ℝ) (z : RealVector (k + 1 + d)) :
    aux_singlyCancellativeLiftA2_rawToTarget k d (((u, s), q), z) =
      let c := aux_prismCoordinates (k + 1 + d) (k + 1) (by omega) (u, (s, z))
      ((c.1, q), (aux_singlyCancellativeLiftA2_newPrismTailEquiv k d).symm c.2) := by sorry
