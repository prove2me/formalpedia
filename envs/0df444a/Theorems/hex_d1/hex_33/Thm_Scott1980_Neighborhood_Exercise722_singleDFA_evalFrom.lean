-- Prove2me | Theorems.hex_d1.hex_33.Thm_Scott1980_Neighborhood_Exercise722_singleDFA_evalFrom
-- name    : Scott1980.Neighborhood.Exercise722.singleDFA_evalFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:53:36.73607+00:00
-- url     : https://prove2.me/theorems/d133f807-724a-400b-919b-855e7571643c
-- title:
--   Exercise722: single DFA eval From
-- statement:
--   From state `some k`, reading `w` reaches `some (k+|w|)` exactly when `w` is a prefix of the
--   suffix `σ.drop k` (i.e. `w` continues `σ` from position `k` without diverging); otherwise it dies.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L83-L125
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L83-L125

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability

theorem Scott1980.Neighborhood.Exercise722.singleDFA_evalFrom (σ : List Bool) (w : List Bool) (k : Fin (σ.length + 1)) :
    (singleDFA σ).evalFrom (some k) w =
      if h : w <+: List.drop (k : ℕ) σ
      then some ⟨(k : ℕ) + w.length, by
        have hlen := h.length_le
        rw [List.length_drop] at hlen
        have := k.isLt
        omega⟩
      else none := by sorry
