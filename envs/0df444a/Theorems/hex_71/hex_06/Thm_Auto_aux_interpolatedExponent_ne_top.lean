-- Prove2me | Theorems.hex_71.hex_06.Thm_Auto_aux_interpolatedExponent_ne_top
-- name    : Auto.aux_interpolatedExponent_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:38:57.544538+00:00
-- url     : https://prove2.me/theorems/7106e7ec-6251-5dd0-aa87-1c3283eb3153
-- title:
--   Auto: aux interpolated Exponent ne top
-- statement:
--   The singleton inequalities in the exponent polytope keep every interpolated
--   input exponent finite.  This supplies the density hypothesis for the
--   multilinear interpolation extension.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2647-L2660
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2647-L2660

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

theorem Auto.aux_interpolatedExponent_ne_top {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hpoly : (fun i ↦ ((p i)⁻¹).toReal) ∈ endpointPolytope n) :
    ∀ i, p i ≠ ∞ := by sorry
