-- Prove2me | Theorems.hex_70.hex_8c.Thm_Auto_rpow_interval_lower
-- name    : Auto.rpow_interval_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:41.017211+00:00
-- url     : https://prove2.me/theorems/708cebcb-c5c5-5f48-96fe-ba9fd6ccc984
-- title:
--   Auto: rpow interval lower
-- statement:
--   The Auto construction uses the rpow interval lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L357-L379
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L357-L379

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

theorem Auto.rpow_interval_lower {p : ℝ} (hp : 1 < p) (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-p) ≤
      ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (-p) := by sorry
