-- Prove2me | Theorems.hex_5a.hex_b0.Thm_FirstHitGateCount_minimum_binary_gate_count
-- name    : FirstHitGateCount.minimum_binary_gate_count
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:35:42.402243+00:00
-- url     : https://prove2.me/theorems/5ab06452-7972-5ec8-921f-c6600437fd3e
-- title:
--   Exact binary-gate count for an ordered first-hit Boolean selector
-- statement:
--   Let the last nondefault label have zero-based position h in an ordered selector with independently assignable input wires. Its precise minimum number of binary gates is h when NOT gates and constants are not charged. Arbitrary sharing is allowed; the lower bound even permits any Boolean binary gate. The attaining construction uses only AND, OR and NOT.
-- source:
--   Formalized research result, inventory entry P09-03.

import Definitions.hex_1b.hex_2c.Def_B66P0903
open FirstHitGateCount

theorem FirstHitGateCount.minimum_binary_gate_count {A : Type} (xs : List Bool) (d : Bool) (w : Fin (xs.length+1) ↪ A) : IsLeast {n : Nat | ∃ t : FirstHitGateCount.Net A, FirstHitGateCount.gates t = n ∧ ∀ v : A → Bool, FirstHitGateCount.value t v = FirstHitGateCount.select xs d (fun i => v (w i))} xs.length := by sorry
