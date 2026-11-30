-- Prove2me | Theorems.hex_ac.hex_a5.Thm_Set_Finite_iInf_mem_image
-- name    : Set.Finite.iInf_mem_image
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:17:32.284877+00:00
-- url     : https://prove2.me/theorems/aca5a451-a7af-4c70-830c-1d69f33cc0a1
-- title:
--   Set Finite: i Inf mem image
-- statement:
--   The source theorem `Set.Finite.iInf_mem_image` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/FiniteInf.lean#L52-L55

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed



variable {α ι : Type*} [CompleteLinearOrder α]

-- Move those next to the ciInf/ciSup versions

theorem Set.Finite.iInf_mem_image (f : ι → α) {s : Set ι} (h : s.Nonempty) (hs : s.Finite) :
    ⨅ i ∈ s, f i ∈ f '' s := by sorry
