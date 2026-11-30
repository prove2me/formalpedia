-- Prove2me | Theorems.hex_8b.hex_88.Thm_Auto_aux_endpointWeight_formula
-- name    : Auto.aux_endpointWeight_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:31.091785+00:00
-- url     : https://prove2.me/theorems/8b88ebdb-5561-41b3-b86d-0bc5564a7f88
-- title:
--   Auto: aux endpoint Weight formula
-- statement:
--   The explicit endpoint exponents have the reciprocal vector used to define
--   `endpointPolytope`.  This connects the finite interpolation endpoints to the
--   convex-hull hypothesis.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2689-L2710
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2689-L2710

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

theorem Auto.aux_endpointWeight_formula : ∀ (n : ℕ) (i : Fin n),
    endpointWeight n i =
      2 ^ (n + 1 - (i.val + min (n - i.val) 2)) := by sorry
