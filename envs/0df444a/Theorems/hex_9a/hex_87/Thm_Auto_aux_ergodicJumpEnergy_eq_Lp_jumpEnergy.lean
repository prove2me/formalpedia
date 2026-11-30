-- Prove2me | Theorems.hex_9a.hex_87.Thm_Auto_aux_ergodicJumpEnergy_eq_Lp_jumpEnergy
-- name    : Auto.aux_ergodicJumpEnergy_eq_Lp_jumpEnergy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:25.562317+00:00
-- url     : https://prove2.me/theorems/9a875b03-c07f-5e3a-b9dd-0aa3d5fafed2
-- title:
--   Auto: aux ergodic Jump Energy eq Lp jump Energy
-- statement:
--   The raw jump energy agrees with the jump energy of the corresponding
--   `L²`-valued sequence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L264-L274
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L264-L274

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

theorem Auto.aux_ergodicJumpEnergy_eq_Lp_jumpEnergy {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {n J : ℕ} (hn : 0 < n)
    (S : aux_ErgodicSystem X μ n) (N : Fin (J + 1) → ℕ)
    (f : Fin n → X → ℂ) (hf : ∀ i, MemLp (f i) (2 * n) μ) :
    aux_ergodicJumpEnergy S N f =
      ∑ j : Fin J, ‖aux_ergodicAverageLp hn S f hf (N j.succ) -
        aux_ergodicAverageLp hn S f hf (N j.castSucc)‖ₑ ^ 2 := by sorry
