-- Prove2me | Theorems.hex_aa.hex_73.Thm_Auto_aux_measurePreserving_prismPullbackSkew
-- name    : Auto.aux_measurePreserving_prismPullbackSkew
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:14.571938+00:00
-- url     : https://prove2.me/theorems/aa73d86b-6538-5856-b455-f044334a60db
-- title:
--   Auto: aux measure Preserving prism Pullback Skew
-- statement:
--   The prism pullback is jointly measure preserving after adjoining its affine
--   parameters.  This packages the fibrewise Haar preservation into the skew
--   product required for integrability estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1717-L1737
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1717-L1737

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

theorem Auto.aux_measurePreserving_prismPullbackSkew (n k : ℕ) (hkn : k ≤ n)
    (h : Fin k → Fin 2) (i : Fin (n - k + 1)) :
    MeasurePreserving
      (fun p : (RealVector k × ℝ) × RealVector n =>
        (p.1, aux_prismPullback n k hkn h i p.1.1 p.1.2 p.2)) volume volume := by sorry
