-- Prove2me | Theorems.hex_9c.hex_85.Thm_Auto_aux_kernelSequenceSeminorm_fintype_sum_const_mul_le
-- name    : Auto.aux_kernelSequenceSeminorm_fintype_sum_const_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:34:01.001954+00:00
-- url     : https://prove2.me/theorems/9c85b3ab-f3b4-54ea-991a-0bdd448ea09f
-- title:
--   Auto: aux kernel Sequence Seminorm fintype sum const mul le
-- statement:
--   The seminorm of a finite nonnegative-scalar combination is bounded by the
--   corresponding finite sum of scalar seminorm bounds.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2354-L2361
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2354-L2361

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_kernelSequenceSeminorm_fintype_sum_const_mul_le
    {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {β : Type*} [Fintype β] (S : β → KernelSequence r)
    (hS : ∀ b, MemKernelSequence r (S b)) (c : ℝ) (hc : 0 ≤ c) :
    kernelSequenceSeminorm n r hr hrn (fun j y => ∑ b, c * S b j y) ≤
      ∑ b, ENNReal.ofReal c * kernelSequenceSeminorm n r hr hrn (S b) := by sorry
