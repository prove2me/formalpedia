-- Prove2me | Theorems.hex_a2.hex_2a.Thm_Auto_C_ergodic_jump_estimate_interpolation_pos
-- name    : Auto.C_ergodic_jump_estimate_interpolation_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T02:22:30.597245+00:00
-- url     : https://prove2.me/theorems/a22a6103-8476-4001-af92-624324763490
-- title:
--   Auto: C ergodic jump estimate interpolation pos
-- statement:
--   Under the exponent-polytope hypotheses, the general ergodic jump constant
--   is strictly positive.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5710-L5719
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5710-L5719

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

theorem Auto.C_ergodic_jump_estimate_interpolation_pos {n : ℕ} (_hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (_hp : ∀ i, 1 ≤ p i)
    (_hsum : (∑ i, ((p i)⁻¹).toReal) = 1 / 2)
    (_hlower : ∀ I : Finset (Fin n), I.Nonempty →
      (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤ ∑ i ∈ I, ((p i)⁻¹).toReal) :
    0 < C_ergodic_jump_estimate_interpolation n p := by sorry
