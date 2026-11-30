-- Prove2me | Theorems.hex_c0.hex_60.Thm_Finset_iSup_eq_max_u0027__image_p2m_614479a4dbd0
-- name    : Finset.iSup_eq_max_u0027__image_p2m_614479a4dbd0
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:18:59.850082+00:00
-- url     : https://prove2.me/theorems/c0602804-cbf2-49ce-9f97-cb405200b667
-- title:
--   Finset: i Sup eq max image
-- statement:
--   The source theorem `Finset.iSup_eq_max'_image` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/FiniteInf.lean#L19-L35

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed



variable {α ι : Type*} [CompleteLinearOrder α]

-- Move those next to the ciInf/ciSup versions

theorem Finset.iSup_eq_max_u0027__image_p2m_614479a4dbd0 (f : ι → α) {s : Finset ι} (h : s.Nonempty)
    (h' : (s.image f).Nonempty := by simpa using h) :
    ⨆ i ∈ s, f i = (s.image f).max' h' := by sorry
