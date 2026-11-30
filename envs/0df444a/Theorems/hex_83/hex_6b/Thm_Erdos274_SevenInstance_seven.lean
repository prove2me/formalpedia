-- Prove2me | Theorems.hex_83.hex_6b.Thm_Erdos274_SevenInstance_seven
-- name    : Erdos274.SevenInstance.seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:19.440073+00:00
-- url     : https://prove2.me/theorems/836b48b0-014a-5e35-9c1b-a0c2601650f5
-- title:
--   Seven Instance: seven
-- statement:
--   **The residual `p = 7` configuration of step 4 does not exist.**  The
--   hypotheses are those `closure_ineq` needs, at the `p = 7` data.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenInstance.lean#L79-L135
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenInstance.lean#L79-L135

module
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenInstance
open Set ExpWeight ApexCharging SevenClosure DivisorWeight
open scoped ENNReal NNReal

theorem Erdos274.SevenInstance.seven {κ : Type*} {t t₃ t₅ : ℕ}
    (ht : t = orderOf (2 : ZMod 7)) (ht₃ : t₃ = orderOf (3 : ZMod 7))
    (ht₅ : t₅ = orderOf (5 : ZMod 7))
    {H₀ A B : Finset (Fin 4 → ℕ)} (hH₀ : IsAntichain (· ≤ ·) (H₀ : Set (Fin 4 → ℕ)))
    (hne : H₀.Nonempty)
    {J J₇₈ : Finset κ} (hJ : J₇₈ ⊆ J) (hd l : κ → Fin 4 → ℕ)
    (hhd : ∀ p ∈ J, hd p ∈ up (H₀ : Set (Fin 4 → ℕ)))
    (hCB : ∀ p ∈ J, Pi.single 3 1 ≤ l p ∨ Pi.single 0 t ≤ l p ∨
      ∃ f ∈ ({Pi.single 1 t₃, Pi.single 2 t₅} : Finset (Fin 4 → ℕ)), f ≤ l p)
    (h78 : ∀ p ∈ J₇₈, Pi.single 3 1 ≤ l p ∨ Pi.single 0 t ≤ l p)
    (hinj : Set.InjOn (fun p ↦ hd p + l p) J)
    (hA : ∀ p ∈ J, hd p ∈ H₀ → l p = Pi.single 3 1 → hd p ∈ A)
    (hB : ∀ p ∈ J, hd p ∈ H₀ → l p = Pi.single 0 t → hd p ∈ B)
    (ν a₇ a₈ : ℝ≥0∞)
    (hν : ν ≤ ∑ p ∈ J, w (ratio q) (hd p + l p))
    (ha : a₇ + a₈ ≤ ∑ p ∈ J₇₈, w (ratio q) (hd p + l p))
    (hLO : W (ratio q) (up (H₀ : Set (Fin 4 → ℕ))) ≤ W (ratio q) univ * ν)
    (hLOA : W (ratio q) (up (A : Set (Fin 4 → ℕ))) ≤ W (ratio q) univ * a₇)
    (hLOB : W (ratio q) (up (B : Set (Fin 4 → ℕ))) ≤ W (ratio q) univ * a₈) : False := by sorry
