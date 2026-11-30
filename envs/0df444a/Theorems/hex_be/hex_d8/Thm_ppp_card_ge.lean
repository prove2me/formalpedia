-- Prove2me | Theorems.hex_be.hex_d8.Thm_ppp_card_ge
-- name    : ppp_card_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T19:54:22.396228+00:00
-- url     : https://prove2.me/theorems/bed8bb43-f435-5ca6-9875-1ce2f125f763
-- title:
--   ppp card ge: ppp card ge
-- statement:
--   The ppp card ge construction uses the ppp card ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Eyali1001/scc-group-barrier/blob/6e572ed4367b37cfd89830f2fa99f4705d300c93/Solution.lean#L49-L72
-- source:
--   https://github.com/Eyali1001/scc-group-barrier/blob/6e572ed4367b37cfd89830f2fa99f4705d300c93/Solution.lean#L49-L72

module
public import Mathlib
public import Definitions.hex_07.hex_f9.Def_SCCThm8_Rigidity
public import Definitions.hex_22.hex_f9.Def_SCCThm8_Counting
public import Definitions.hex_ab.hex_37.Def_SCCThm8_Numeric
public import Definitions.hex_2c.hex_86.Def_SCCThm8_Degeneration
public import Definitions.hex_a6.hex_d0.Def_SCCThm8_PowerDegeneration
public import Definitions.hex_14.hex_f9.Def_SCCGroupBarrier_Solution
set_option autoImplicit true
@[expose] public section
public section
open Finset

theorem ppp_card_ge {G : Type*} [Group G] [Fintype G] (k : ℕ) (hk : 2 ≤ k)
    (f₁ f₂ f₃ : Finset (Fin (3 * k)) → G)
    (hPPP : ∀ A B C : Finset (Fin (3 * k)), A.card = k → B.card = k → C.card = k →
      (f₁ A * f₂ B * f₃ C = 1 ↔ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)) :
    2 ^ (3 * k - 1) ≤ Fintype.card G := by sorry
