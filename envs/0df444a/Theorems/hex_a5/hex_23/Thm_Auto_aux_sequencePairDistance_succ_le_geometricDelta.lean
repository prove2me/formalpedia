-- Prove2me | Theorems.hex_a5.hex_23.Thm_Auto_aux_sequencePairDistance_succ_le_geometricDelta
-- name    : Auto.aux_sequencePairDistance_succ_le_geometricDelta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:03:48.643986+00:00
-- url     : https://prove2.me/theorems/a523cc65-993e-5054-b51c-ae8715730a7b
-- title:
--   Auto: aux sequence Pair Distance succ le geometric Delta
-- statement:
--   This auxiliary bound says that the distance of the two scale sequences at a fixed index
--   is absorbed by the manuscript's global parameter $\Delta_\gamma$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L583-L603
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L583-L603

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_sequencePairDistance_succ_le_geometricDelta {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) :
    sequencePairDistance (γ.scales i) + 1 ≤ (geometricDelta γ : WithTop ℕ) := by sorry
