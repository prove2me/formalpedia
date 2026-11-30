-- Prove2me | Theorems.hex_d1.hex_c3.Thm_Auto_aux_measurePreserving_cubeDifferenceProd
-- name    : Auto.aux_measurePreserving_cubeDifferenceProd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:16.397492+00:00
-- url     : https://prove2.me/theorems/d1c3fabc-eafd-4dd7-954c-7e5de034da34
-- title:
--   Auto: aux measure Preserving cube Difference Prod
-- statement:
--   Auxiliary product extension of the cube shear.  It transports the full
--   `(y⁰,y¹,x)` integration space in the cube Brascamp--Lieb proof.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L469-L478
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L469-L478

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

theorem Auto.aux_measurePreserving_cubeDifferenceProd (d r : ℕ) :
    MeasurePreserving
      (fun p : (RealVector d × RealVector d) × RealVector r =>
        ((p.1.1, p.1.1 + p.1.2), p.2)) volume volume := by sorry
