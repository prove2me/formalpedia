-- Prove2me | Theorems.hex_67.hex_ed.Thm_Auto_twistedAverageAtScale_eq_reduction
-- name    : Auto.twistedAverageAtScale_eq_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:23.134038+00:00
-- url     : https://prove2.me/theorems/67ed19cd-d922-5260-ba32-7c965b794214
-- title:
--   Auto: twisted Average At Scale eq reduction
-- statement:
--   The Auto construction uses the twisted Average At Scale eq reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L122-L126
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L122-L126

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

theorem Auto.twistedAverageAtScale_eq_reduction {n : ℕ} (t : ℝ) (χ : ℝ → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    aux_rte_twistedAverageAtScale t χ f =
      Auto.twistedAverageAtScale t χ f := by sorry
