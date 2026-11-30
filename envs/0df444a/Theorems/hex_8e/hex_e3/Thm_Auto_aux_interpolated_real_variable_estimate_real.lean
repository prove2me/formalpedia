-- Prove2me | Theorems.hex_8e.hex_e3.Thm_Auto_aux_interpolated_real_variable_estimate_real
-- name    : Auto.aux_interpolated_real_variable_estimate_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:45.980479+00:00
-- url     : https://prove2.me/theorems/8ee3358f-d5e8-5245-a643-b3e9c88a111c
-- title:
--   Auto: aux interpolated real variable estimate real
-- statement:
--   The real-input component of
--   `interpolated_real_variable_estimate`, exposed for Calderón transference.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5305-L5322
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5305-L5322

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

theorem Auto.aux_interpolated_real_variable_estimate_real {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hsum : (∑ i, ((p i)⁻¹).toReal) = 1 / 2)
    (hlower : ∀ I : Finset (Fin n), I.Nonempty →
      (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤ ∑ i ∈ I, ((p i)⁻¹).toReal)
    (J : ℕ) (hJ : 0 < J) (t : Fin (J + 1) → ℝ)
    (ht : StrictMono t) (htpos : ∀ j, 0 < t j)
    (f : Fin n → rteRealVector n → ℝ) (hf : ∀ i, MemLp (f i) (p i) volume) :
    endpointEnergy J t unitIntervalKernel f ≤
      ENNReal.ofReal (C_interpolated_real_variable_estimate n) *
        ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by sorry
