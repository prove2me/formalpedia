-- Prove2me | Theorems.hex_4e.hex_2c.Thm_Auto_mem_convexHull_perm_iff_lower_subset_bounds
-- name    : Auto.mem_convexHull_perm_iff_lower_subset_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:33.854071+00:00
-- url     : https://prove2.me/theorems/4e2ca86e-58a3-596b-b64c-8a683d794bcc
-- title:
--   Auto: mem convex Hull perm iff lower subset bounds
-- statement:
--   The abstract permutahedron criterion underlying the range-of-exponents proposition.
--   The endpoint arithmetic is isolated in `hendpoint` and `hprefix`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1505-L1548
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1505-L1548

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

theorem Auto.mem_convexHull_perm_iff_lower_subset_bounds {n : ℕ} (b x : Fin n → ℝ)
    (S : ℝ) (lower : ℕ → ℝ)
    (hbSum : ∑ i, b i = S)
    (hendpoint : ∀ σ : Equiv.Perm (Fin n),
      (∑ i, b (σ i)) = S ∧ ∀ I : Finset (Fin n), I.Nonempty →
        lower I.card ≤ ∑ i ∈ I, b (σ i))
    (hprefix : ∀ (k : ℕ) (hk : k ≤ n), k < n →
      prefixSum b k hk = S - lower (n - k)) :
    x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ fun i ↦ b (σ i)) ↔
      (∑ i, x i) = S ∧ ∀ I : Finset (Fin n), I.Nonempty → lower I.card ≤ ∑ i ∈ I, x i := by sorry
