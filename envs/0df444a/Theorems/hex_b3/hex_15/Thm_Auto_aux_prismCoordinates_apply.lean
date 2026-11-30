-- Prove2me | Theorems.hex_b3.hex_15.Thm_Auto_aux_prismCoordinates_apply
-- name    : Auto.aux_prismCoordinates_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:22:16.642545+00:00
-- url     : https://prove2.me/theorems/b315c957-6661-45a5-89c0-fb0eb6652d69
-- title:
--   Auto: aux prism Coordinates apply
-- statement:
--   The literal form of the global prism coordinate substitution.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1782-L1787
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1782-L1787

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

theorem Auto.aux_prismCoordinates_apply (n k : ℕ) (hkn : k ≤ n) (u a : RealVector k)
    (s : ℝ) (t : RealVector (n - k)) :
    aux_prismCoordinates n k hkn (u, (s, concatVector n k hkn a t)) =
      ((a, a + u), aux_prismFiber s a t) := by sorry
