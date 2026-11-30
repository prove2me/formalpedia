-- Prove2me | Theorems.hex_8f.hex_86.Thm_Auto_aux_complexComponent_memLp_pi
-- name    : Auto.aux_complexComponent_memLp_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:00.591467+00:00
-- url     : https://prove2.me/theorems/8f860655-5dae-4bc8-abec-eab6f18e665e
-- title:
--   Auto: aux complex Component mem Lp pi
-- statement:
--   The Auto construction uses the aux complex Component mem Lp pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5416-L5423
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5416-L5423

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

theorem Auto.aux_complexComponent_memLp_pi {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (ε : Fin n → Fin 2) (f : Fin n → X → ℂ)
    (p : Fin n → ℝ≥0∞) (hf : ∀ i, MemLp (f i) (p i) μ) (i : Fin n) :
    MemLp (complexComponent ε f i) (p i) μ := by sorry
