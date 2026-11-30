-- Prove2me | Theorems.hex_62.hex_20.Thm_Auto_aux_realErgodicJump_memLp_of_energy_le
-- name    : Auto.aux_realErgodicJump_memLp_of_energy_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:01.70133+00:00
-- url     : https://prove2.me/theorems/62203657-eed8-54c8-8529-452764b72151
-- title:
--   Auto: aux real Ergodic Jump mem Lp of energy le
-- statement:
--   A finite real jump-energy bound and measurability give `MemLp` for each
--   individual real jump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5388-L5414
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5388-L5414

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

theorem Auto.aux_realErgodicJump_memLp_of_energy_le {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {n J : ℕ}
    (S : aux_ErgodicSystem X μ n) (N : Fin (J + 1) → ℕ)
    (f : Fin n → X → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (j : Fin J) (B : ℝ≥0∞) (hBtop : B ≠ ∞)
    (henergy : aux_realErgodicJumpEnergy S N f ≤ B) :
    MemLp (fun x ↦ aux_realErgodicAverage S (N j.succ) f x -
      aux_realErgodicAverage S (N j.castSucc) f x) 2 μ := by sorry
