-- Prove2me | Theorems.hex_62.hex_fc.Thm_Nat_one_lt_maxPrimeFac_iff
-- name    : Nat.one_lt_maxPrimeFac_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T19:10:19.419678+00:00
-- url     : https://prove2.me/theorems/62fc914e-a41f-4e27-bc84-2970db18ddc3
-- title:
--   Nat: one lt max Prime Fac iff
-- statement:
--   The Nat construction uses the one lt max Prime Fac iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Nat/MaxPrimeFac.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Nat/MaxPrimeFac.lean#L89-L92

module
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Lattice.Nat
public import Definitions.hex_88.hex_b5.Def_CoprimeAdjacencies_CompatMaxPrimeFac
set_option autoImplicit true
@[expose] public section
public section
open Nat
variable {m n p : ℕ}

theorem Nat.one_lt_maxPrimeFac_iff : ∀ {n : ℕ}, 1 < maxPrimeFac n ↔ 1 < n := by sorry
