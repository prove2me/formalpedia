-- Prove2me | Theorems.hex_89.hex_55.Thm_Gleason_eq_self_of_monotone_sum_eq_one
-- name    : Gleason.eq_self_of_monotone_sum_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:31:01.266943+00:00
-- url     : https://prove2.me/theorems/8955f301-44b8-4014-9f0e-fb20c3b5f6cf
-- title:
--   Gleason: eq self of monotone sum eq one
-- statement:
--   **Warmup Theorem II (CKM §3).** Let `C ⊆ (0, 1)` be countable and `f : ℝ → ℝ` satisfy, on
--   `[0, 1] \ C`: `f 0 = 0`, `f` is monotone, and `f a + f b + f c = 1` whenever `a + b + c = 1`.
--   Then `f a = a` on `[0, 1] \ C`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Warmup.lean#L160-L358
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Warmup.lean#L160-L358

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
set_option autoImplicit false
@[expose] public section
public section
open Gleason

theorem Gleason.eq_self_of_monotone_sum_eq_one {C : Set ℝ} (hC : C.Countable) (hC1 : C ⊆ Set.Ioo 0 1)
    {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hmono : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ∉ C → b ∉ C →
      a < b → f a ≤ f b)
    (hsum : ∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      c ∈ Set.Icc (0 : ℝ) 1 → a ∉ C → b ∉ C → c ∉ C → a + b + c = 1 → f a + f b + f c = 1) :
    ∀ a, a ∈ Set.Icc (0 : ℝ) 1 → a ∉ C → f a = a := by sorry
