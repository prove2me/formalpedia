-- Prove2me | Theorems.hex_bb.hex_17.Thm_B66P01_04_exchange_new_circuit_count
-- name    : B66P01_04.exchange_new_circuit_count
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:26:51.561153+00:00
-- url     : https://prove2.me/theorems/bb1768d3-ef5a-5519-91fd-5584cee56784
-- title:
--   Exact count of changed fundamental circuits in a basis exchange
-- statement:
--   In a finite matroid let B be a base, and suppose that replacing z in B by an external element x gives another base. The actual set of newly appearing fundamental circuits has cardinality equal to the number of old external indices other than x whose fundamental circuit contains z. The old circuit indexed by x is the new one indexed by z, not an additional circuit.
-- source:
--   Formalized research result, inventory entry P01-04.

import Definitions.hex_7f.hex_62.Def_B66P0104
open B66P01_04

theorem B66P01_04.exchange_new_circuit_count {α : Type*} [Finite α] (M : Matroid α) (B : Set α) (z x : α) (hB : M.IsBase B) (hz : z ∈ B) (hx : x ∈ M.E \ B) (hB' : M.IsBase (B66P01_04.swapped B z x)) : M.fundCircuit z (B66P01_04.swapped B z x) = M.fundCircuit x B ∧ Nat.card ↥(B66P01_04.family M (B66P01_04.swapped B z x) \ B66P01_04.family M B) = Nat.card ↥(B66P01_04.affected M B z x) := by sorry
