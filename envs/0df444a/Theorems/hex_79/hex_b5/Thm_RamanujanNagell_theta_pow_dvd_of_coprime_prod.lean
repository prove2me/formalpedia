-- Prove2me | Theorems.hex_79.hex_b5.Thm_RamanujanNagell_theta_pow_dvd_of_coprime_prod
-- name    : RamanujanNagell.theta_pow_dvd_of_coprime_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-20T22:40:08.236296+00:00
-- url     : https://prove2.me/theorems/79b55a81-3278-4405-a78a-d5550ccb195d
-- title:
--   Ramanujan Nagell: theta pow dvd of coprime prod
-- statement:
--   The Ramanujan Nagell construction uses the theta pow dvd of coprime prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/RamanujanNagell/Helpers.lean#L330-L346
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/RamanujanNagell/Helpers.lean#L330-L346

module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.GCD
public import Definitions.hex_67.hex_cc.Def_LeanPool_RamanujanNagell_Helpers
set_option autoImplicit true
@[expose] public section
public section
open RamanujanNagell
open QuadraticAlgebra

theorem RamanujanNagell.theta_pow_dvd_of_coprime_prod (α β : R) (m : ℕ)
    (h_prod : α * β = θ ^ m * θ' ^ m)
    (h_coprime : IsCoprime α β) :
    θ ^ m ∣ α ∨ θ ^ m ∣ β := by sorry
