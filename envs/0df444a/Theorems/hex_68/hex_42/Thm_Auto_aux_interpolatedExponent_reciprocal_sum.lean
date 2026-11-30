-- Prove2me | Theorems.hex_68.hex_42.Thm_Auto_aux_interpolatedExponent_reciprocal_sum
-- name    : Auto.aux_interpolatedExponent_reciprocal_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:23:32.969729+00:00
-- url     : https://prove2.me/theorems/684271e2-f676-5edc-8080-caa21e8c49c3
-- title:
--   Auto: aux interpolated Exponent reciprocal sum
-- statement:
--   The polytope's total reciprocal constraint, transported from real coordinates
--   back to `ENNReal`; this is the scaling relation needed for raw `L²` averages.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2666-L2682
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2666-L2682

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

theorem Auto.aux_interpolatedExponent_reciprocal_sum {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hpoly : (fun i ↦ ((p i)⁻¹).toReal) ∈ endpointPolytope n) :
    ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by sorry
