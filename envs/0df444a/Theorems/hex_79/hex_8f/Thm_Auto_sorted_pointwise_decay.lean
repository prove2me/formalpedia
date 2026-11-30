-- Prove2me | Theorems.hex_79.hex_8f.Thm_Auto_sorted_pointwise_decay
-- name    : Auto.sorted_pointwise_decay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:48.950353+00:00
-- url     : https://prove2.me/theorems/798fa881-64da-590a-912e-1fd27eda5092
-- title:
--   Auto: sorted pointwise decay
-- statement:
--   The Auto construction uses the sorted pointwise decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L877-L920
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L877-L920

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

theorem Auto.sorted_pointwise_decay {B : Type*} [SeminormedAddCommGroup B]
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ)
    (hN : StrictMono N) (hNpos : ∀ j, 0 < N j)
    {r0 D : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0))
    (m : Fin J) :
    ‖a (N (decreasingSort (fun j ↦ ‖a (N j.succ) - a (N j.castSucc)‖) m).succ) -
      a (N (decreasingSort (fun j ↦ ‖a (N j.succ) - a (N j.castSucc)‖) m).castSucc)‖ ≤
      2 ^ (1 - 1 / r0) * √D * ((m.val + 1 : ℕ) : ℝ) ^ (-1 / r0) := by sorry
