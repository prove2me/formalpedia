-- Prove2me | Theorems.hex_db.hex_1d.Thm_Auto_exists_perm_dot_le_of_upper_subset_bounds
-- name    : Auto.exists_perm_dot_le_of_upper_subset_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:18.378228+00:00
-- url     : https://prove2.me/theorems/db1df5bd-a71a-51e6-994d-b837c6aee7d9
-- title:
--   Auto: exists perm dot le of upper subset bounds
-- statement:
--   The finite-dimensional majorization step in the converse direction of the
--   exponent-polytope proposition.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1403-L1490
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1403-L1490

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.exists_perm_dot_le_of_upper_subset_bounds {n : ℕ} (b x : Fin n → ℝ)
    (hsum : ∑ i, x i = ∑ i, b i)
    (hupper : ∀ I : Finset (Fin n),
      ∑ i ∈ I, x i ≤ prefixSum b I.card (by simpa using Finset.card_le_univ I)) :
    ∀ c : Fin n → ℝ, ∃ σ : Equiv.Perm (Fin n),
      ∑ i, c i * x i ≤ ∑ i, c i * b (σ i) := by sorry
