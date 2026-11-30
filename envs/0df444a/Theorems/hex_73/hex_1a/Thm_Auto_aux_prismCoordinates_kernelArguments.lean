-- Prove2me | Theorems.hex_73.hex_1a.Thm_Auto_aux_prismCoordinates_kernelArguments
-- name    : Auto.aux_prismCoordinates_kernelArguments
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:56:49.807026+00:00
-- url     : https://prove2.me/theorems/731a1b3e-51f8-5307-b695-5b365a66e71c
-- title:
--   Auto: aux prism Coordinates kernel Arguments
-- statement:
--   The kernel arguments become exactly `(u,s)` after the prism substitution.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1893-L1915
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1893-L1915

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

theorem Auto.aux_prismCoordinates_kernelArguments (n k : ℕ) (hkn : k ≤ n)
    (u : RealVector k) (s : ℝ) (z : RealVector n) :
    ((aux_prismCoordinates n k hkn (u, (s, z))).1.2 -
        (aux_prismCoordinates n k hkn (u, (s, z))).1.1,
      coordinateSum (aux_prismCoordinates n k hkn (u, (s, z))).1.1 +
        coordinateSum (aux_prismCoordinates n k hkn (u, (s, z))).2) = (u, s) := by sorry
