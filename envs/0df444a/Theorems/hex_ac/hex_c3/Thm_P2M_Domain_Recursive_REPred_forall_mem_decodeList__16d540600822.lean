-- Prove2me | Theorems.hex_ac.hex_c3.Thm_P2M_Domain_Recursive_REPred_forall_mem_decodeList__16d540600822
-- name    : P2M_Domain_Recursive_REPred_forall_mem_decodeList__16d540600822
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:45.320013+00:00
-- url     : https://prove2.me/theorems/acc31b9f-7969-532d-9472-de5247deec13
-- title:
--   P2 M Domain Recursive REPred forall mem decode List  16d540600822: P2 M Domain Recursive REPred forall mem decode List  16d540600822
-- statement:
--   **Parameterised bounded `∀` over a coded list preserves recursive enumerability.** If `p` is an
--   r.e. binary relation then `fun t => ∀ e ∈ decodeList t.2, p t.1 e` is r.e.: re-code the list into the
--   pairs `⟨t.1, e⟩` (`mapPairCode`) and apply the unparameterised `forall_mem_decodeList`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1421-L1435
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1421-L1435

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
set_option autoImplicit true
open Domain Domain.Recursive

theorem P2M_Domain_Recursive_REPred_forall_mem_decodeList__16d540600822 {p : ℕ → ℕ → Prop} (hp : REPred₂ p) :
    REPred (fun t => ∀ e ∈ decodeList t.unpair.2, p t.unpair.1 e) := by sorry

alias «Domain».«Recursive».«REPred».«forall_mem_decodeList₂» := P2M_Domain_Recursive_REPred_forall_mem_decodeList__16d540600822
