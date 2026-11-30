-- Prove2me | Theorems.hex_74.hex_9d.Thm_Finset_Nonempty_sSup_eq_max_u0027__p2m_c7f74e461e03
-- name    : Finset.Nonempty.sSup_eq_max_u0027__p2m_c7f74e461e03
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:18:57.857264+00:00
-- url     : https://prove2.me/theorems/749dbc87-818f-5b4d-836a-a49776fa644d
-- title:
--   Finset Nonempty: s Sup eq max
-- statement:
--   The source theorem `Finset.Nonempty.sSup_eq_max'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/FiniteInf.lean#L16-L17

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed



variable {α ι : Type*} [CompleteLinearOrder α]

-- Move those next to the ciInf/ciSup versions

theorem Finset.Nonempty.sSup_eq_max_u0027__p2m_c7f74e461e03 {s : Finset α} (h : s.Nonempty) : sSup ↑s = s.max' h := by sorry
