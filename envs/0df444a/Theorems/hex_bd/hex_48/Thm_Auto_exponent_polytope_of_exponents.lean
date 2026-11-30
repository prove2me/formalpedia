-- Prove2me | Theorems.hex_bd.hex_48.Thm_Auto_exponent_polytope_of_exponents
-- name    : Auto.exponent_polytope_of_exponents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:25:27.583131+00:00
-- url     : https://prove2.me/theorems/bd48aeb8-9a40-5316-805c-6d52577f7c3d
-- title:
--   Auto: exponent polytope of exponents
-- statement:
--   **Proposition (Range of exponents).**
--
--   Let $p_i\in[1,\infty]$ for $i\in[n)$. The vector $(p_i^{-1})_{i\in[n)}$ belongs to the convex hull
--   of the permutations of
--
--   $$
--   (2^{-2},2^{-3},\ldots,2^{-n},2^{-n})
--   $$
--
--   if and only if
--
--   $$
--   \sum_{i\in[n)}p_i^{-1}=\tfrac12
--   $$
--
--   and, for every nonempty $I\subset[n)$,
--
--   $$
--   \sum_{i\in I}p_i^{-1}\ge 2^{|I|-n-1}.
--   $$
--
--   See also `Auto.exponent_polytope`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1854-L1860
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1854-L1860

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

theorem Auto.exponent_polytope_of_exponents {m : ℕ} (hm : 2 ≤ m)
    (p : Fin m → ℝ≥0∞) (_hp : ∀ i, 1 ≤ p i) :
    (fun i ↦ ((p i)⁻¹).toReal) ∈ endpointPolytope m ↔
      (∑ i, ((p i)⁻¹).toReal) = 1 / 2 ∧
        ∀ I : Finset (Fin m), I.Nonempty →
          (2 : ℝ) ^ I.card / (2 : ℝ) ^ (m + 1) ≤ ∑ i ∈ I, ((p i)⁻¹).toReal := by sorry
