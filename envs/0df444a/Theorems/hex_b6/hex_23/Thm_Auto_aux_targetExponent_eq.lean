-- Prove2me | Theorems.hex_b6.hex_23.Thm_Auto_aux_targetExponent_eq
-- name    : Auto.aux_targetExponent_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:16.171192+00:00
-- url     : https://prove2.me/theorems/b623d085-5007-55e5-90fe-f1bb2c53f367
-- title:
--   Auto: aux target Exponent eq
-- statement:
--   The Auto construction uses the aux target Exponent eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4843-L4855
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4843-L4855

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

theorem Auto.aux_targetExponent_eq
    {m : ℕ} (p : Fin (m + 1) → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hptop : ∀ i, p i ≠ ∞) (i : Fin (m + 1)) :
    Auto.multilinearExponentOfReciprocal (fun j ↦ ((p j)⁻¹).toReal) i = p i := by sorry
