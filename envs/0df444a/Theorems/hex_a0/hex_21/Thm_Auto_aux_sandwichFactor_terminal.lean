-- Prove2me | Theorems.hex_a0.hex_21.Thm_Auto_aux_sandwichFactor_terminal
-- name    : Auto.aux_sandwichFactor_terminal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:42:02.982848+00:00
-- url     : https://prove2.me/theorems/a02184be-a5bc-56d6-a728-8fe817f5231b
-- title:
--   Auto: aux sandwich Factor terminal
-- statement:
--   The Auto construction uses the aux sandwich Factor terminal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1821-L1836
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1821-L1836

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_sandwichFactor_terminal {k : ℕ} (i : Fin k) (a b c : Fin k → ℝ) :
    (∏ m, if m < i then a m else if i < m then b m else c m) =
      (∏ m ∈ Finset.univ.filter (fun m => m < i), a m) * c i *
        ∏ m ∈ Finset.univ.filter (fun m => i < m), b m := by sorry
