-- Prove2me | Theorems.hex_b3.hex_52.Thm_Erdos274_Step4Closure_union_shift_bound
-- name    : Erdos274.Step4Closure.union_shift_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:44.821791+00:00
-- url     : https://prove2.me/theorems/b352832d-705f-4817-94bd-2ed80a5115b6
-- title:
--   Step4 Closure: union shift bound
-- statement:
--   **The refined union bound.**  If distinct points `g j` lie in
--   `(U + e₀) ∪ ⋃ₐ (U + eₐ)`, then
--   `∑ⱼ w(gⱼ) + ∑ₐ w(e₀)w(eₐ)W(U) ≤ (w(e₀) + ∑ₐ w(eₐ))·W(U)`: the part of
--   `U + eₐ` inside `U + e₀ + eₐ ⊆ U + e₀` is not counted twice.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Closure.lean#L65-L101
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Closure.lean#L65-L101

module
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Closure
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight SevenJoin PrimeOrder
open scoped ENNReal NNReal
universe u v
variable {ι κ α : Type*} [Fintype ι]

theorem Erdos274.Step4Closure.union_shift_bound (r : ι → ℝ≥0∞) (H : Set (ι → ℕ)) (e₀ : ι → ℕ) (s : Finset α)
    (e : α → ι → ℕ) (J : Finset κ) (g : κ → ι → ℕ) (hinj : Set.InjOn g J)
    (hg : ∀ j ∈ J, g j ∈ shift e₀ (up H) ∪ ⋃ a ∈ s, shift (e a) (up H)) :
    ∑ j ∈ J, w r (g j) + ∑ a ∈ s, w r e₀ * w r (e a) * W r (up H) ≤
      (w r e₀ + ∑ a ∈ s, w r (e a)) * W r (up H) := by sorry
