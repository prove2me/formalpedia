-- Prove2me | Theorems.hex_8b.hex_08.Thm_Auto_aux_symmetric_exponent_conditions
-- name    : Auto.aux_symmetric_exponent_conditions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:06.929292+00:00
-- url     : https://prove2.me/theorems/8b08c227-a422-42b7-82f6-43f43abfad82
-- title:
--   Auto: aux symmetric exponent conditions
-- statement:
--   The Auto construction uses the aux symmetric exponent conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5721-L5745
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5721-L5745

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
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_symmetric_exponent_conditions {n : ℕ} (hn : 2 ≤ n) :
    (∀ _i : Fin n, 1 ≤ (2 * n : ℝ≥0∞)) ∧
      (∑ _i : Fin n, ((2 * n : ℝ≥0∞)⁻¹).toReal) = 1 / 2 ∧
        ∀ I : Finset (Fin n), I.Nonempty →
          (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤
            ∑ _i ∈ I, ((2 * n : ℝ≥0∞)⁻¹).toReal := by sorry
