-- Prove2me | Theorems.hex_b2.hex_3b.Thm_Erdos274_SevenClosure_W_up_le
-- name    : Erdos274.SevenClosure.W_up_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:38:13.033054+00:00
-- url     : https://prove2.me/theorems/b23b2184-6d7d-4013-8307-768e386d1a88
-- title:
--   Seven Closure: W up le
-- statement:
--   Compatibility wrapper for the generic up-set weight bound.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenClosure.lean#L63-L65
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenClosure.lean#L63-L65

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
public import Theorems.hex_d6.hex_f6.Thm_Erdos274_ApexCharging_W_up_le

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenClosure
open Set ExpWeight ApexCharging
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}

theorem Erdos274.SevenClosure.W_up_le (H₀ A : Finset (ι → ℕ)) :
    W r (up (H₀ : Set (ι → ℕ))) ≤ W r (up (A : Set (ι → ℕ))) + W r univ * ∑ h ∈ H₀ \ A, w r h := by sorry
