-- Prove2me | Theorems.hex_c3.hex_bc.Thm_Auto_aux_measurePreserving_scalarTranslation
-- name    : Auto.aux_measurePreserving_scalarTranslation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:10:37.488749+00:00
-- url     : https://prove2.me/theorems/c3bcc8b1-a415-4e13-89c9-3f1ced51a649
-- title:
--   Auto: aux measure Preserving scalar Translation
-- statement:
--   Auxiliary fibrewise scalar translation.  It is obtained from the preceding
--   reflection-and-translation map by one more Haar-preserving reflection.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1316-L1336
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1316-L1336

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

theorem Auto.aux_measurePreserving_scalarTranslation (d : ℕ) (c : RealVector d → ℝ)
    (hc : Continuous c) :
    MeasurePreserving (fun p : ℝ × RealVector d => (p.1 + c p.2, p.2))
      volume volume := by sorry
