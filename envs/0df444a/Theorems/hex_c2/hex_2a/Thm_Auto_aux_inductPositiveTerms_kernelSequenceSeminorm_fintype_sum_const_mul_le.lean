-- Prove2me | Theorems.hex_c2.hex_2a.Thm_Auto_aux_inductPositiveTerms_kernelSequenceSeminorm_fintype_sum_const_mul_le
-- name    : Auto.aux_inductPositiveTerms.kernelSequenceSeminorm_fintype_sum_const_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:29:32.132034+00:00
-- url     : https://prove2.me/theorems/c22a7003-dc0f-5cd6-b7fb-09aeedf967e4
-- title:
--   aux induct Positive Terms: kernel Sequence Seminorm fintype sum const mul le
-- statement:
--   The aux induct Positive Terms construction uses the kernel Sequence Seminorm fintype sum const mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1591-L1609
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1591-L1609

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
open Auto.aux_inductPositiveTerms

theorem Auto.aux_inductPositiveTerms.kernelSequenceSeminorm_fintype_sum_const_mul_le
    {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {β : Type*} [Fintype β] (S : β → KernelSequence r)
    (hS : ∀ b, MemKernelSequence r (S b)) (c : ℝ) (hc : 0 ≤ c) :
    kernelSequenceSeminorm n r hr hrn (fun j y => ∑ b, c * S b j y) ≤
      ∑ b, ENNReal.ofReal c * kernelSequenceSeminorm n r hr hrn (S b) := by sorry
