-- Prove2me | Theorems.hex_7d.hex_50.Thm_Auto_ennreal_chain_root_le_of_real_bound
-- name    : Auto.ennreal_chain_root_le_of_real_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:57.110824+00:00
-- url     : https://prove2.me/theorems/7d504255-6684-5bc2-9608-a01bece30cd1
-- title:
--   Auto: ennreal chain root le of real bound
-- statement:
--   The Auto construction uses the ennreal chain root le of real bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L969-L979
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L969-L979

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

theorem Auto.ennreal_chain_root_le_of_real_bound {B : Type*} [SeminormedAddCommGroup B]
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ) {r C q : ℝ}
    (hr : 0 < r)
    (hsum : (∑ j : Fin J, ‖a (N j.succ) - a (N j.castSucc)‖ ^ r) ≤ C ^ r * q) :
    (∑ j : Fin J,
      (‖a (N j.succ) - a (N j.castSucc)‖₊ : ℝ≥0∞) ^ r) ^ r⁻¹ ≤
      (ENNReal.ofReal (C ^ r * q)) ^ r⁻¹ := by sorry
