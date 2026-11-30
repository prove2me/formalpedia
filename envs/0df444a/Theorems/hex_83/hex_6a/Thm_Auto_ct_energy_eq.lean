-- Prove2me | Theorems.hex_83.hex_6a.Thm_Auto_ct_energy_eq
-- name    : Auto.ct_energy_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:50.755883+00:00
-- url     : https://prove2.me/theorems/836ac977-0f5f-42f0-b760-74127d3a18aa
-- title:
--   Auto: ct energy eq
-- statement:
--   The Auto construction uses the ct energy eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5485-L5489
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5485-L5489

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

theorem Auto.ct_energy_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n J : ℕ} (S : aux_ErgodicSystem X μ n)
    (N : Fin (J + 1) → ℕ) (f : Fin n → X → ℝ) :
    Auto.realErgodicJumpEnergy (ctSystem S) N f =
      aux_realErgodicJumpEnergy S N f := by sorry
