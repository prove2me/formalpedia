-- Prove2me | Theorems.hex_cc.hex_81.Thm_CatalyticNC2_endCuts_eq_filter
-- name    : CatalyticNC2.endCuts_eq_filter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:43:52.575654+00:00
-- url     : https://prove2.me/theorems/cc817f3e-912d-5048-bb6c-e879a3574862
-- title:
--   The end cuts of a set are its boundary cuts in increasing order
-- statement:
--   Let $X$ be a set of positions in $\{0,\dots,w-1\}$. Its list of end cuts $a_1,b_1,\dots,a_r,b_r$ (the ends of its maximal physical intervals) is the list of all cuts $c\in\{0,\dots,w\}$, in increasing order, for which exactly one of the positions $c-1$ and $c$ lies in $X$.
--
--   So the list can be produced by one left-to-right scan over the cuts.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 5, Section 3, paragraph "Joint transition tables" (maximal physical intervals of $X$ in increasing physical order)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout

namespace CatalyticNC2

theorem endCuts_eq_filter {w : ℕ} (X : Finset (Fin w)) :
    endCuts X =
      (List.range (w + 1)).filter fun c =>
        decide (c ∈ X.image fun x => x.val + 1) != decide (c ∈ X.image fun x => x.val) := by sorry

end CatalyticNC2
