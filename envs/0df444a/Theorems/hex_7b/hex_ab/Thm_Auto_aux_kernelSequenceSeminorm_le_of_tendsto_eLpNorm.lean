-- Prove2me | Theorems.hex_7b.hex_ab.Thm_Auto_aux_kernelSequenceSeminorm_le_of_tendsto_eLpNorm
-- name    : Auto.aux_kernelSequenceSeminorm_le_of_tendsto_eLpNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:22:09.987341+00:00
-- url     : https://prove2.me/theorems/7bab1ddb-078f-5ec5-bfb9-1cbd0520c43f
-- title:
--   Auto: aux kernel Sequence Seminorm le of tendsto e Lp Norm
-- statement:
--   A kernel sequence is bounded by a uniform limit of finite partial approximants.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L891-L1005
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L891-L1005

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

theorem Auto.aux_kernelSequenceSeminorm_le_of_tendsto_eLpNorm
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (M : KernelSequence k) (P : ℕ → KernelSequence k) (A : ℝ≥0∞)
    (hM : MemKernelSequence k M) (hP : ∀ N, MemKernelSequence k (P N))
    (hbound : ∀ N, kernelSequenceSeminorm n k hk hkn (P N) ≤ A)
    (hconv : ∀ J : {J : ℕ // 0 < J}, Tendsto (fun N => eLpNorm
      (fun y => (∑ j ∈ Finset.range J.1, P N (j : ℤ) y) -
        ∑ j ∈ Finset.range J.1, M (j : ℤ) y) 1 volume) atTop (nhds 0)) :
    kernelSequenceSeminorm n k hk hkn M ≤ A := by sorry
