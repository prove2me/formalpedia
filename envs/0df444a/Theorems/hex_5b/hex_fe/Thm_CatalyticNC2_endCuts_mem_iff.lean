-- Prove2me | Theorems.hex_5b.hex_fe.Thm_CatalyticNC2_endCuts_mem_iff
-- name    : CatalyticNC2.endCuts_mem_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:44:06.335286+00:00
-- url     : https://prove2.me/theorems/5bfe6256-93af-5df0-ad71-5c3e8474089e
-- title:
--   Membership in a set from its end cuts by parity
-- statement:
--   Let $X$ be a set of positions and $x$ a position. Then $x\in X$ if and only if the number of end cuts of $X$ that are at most $x$ is odd.
--
--   So membership can be tracked during a scan by toggling a flag at each end cut.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 5, Section 3, paragraph "Joint transition tables"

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

theorem endCuts_mem_iff {w : ℕ} (X : Finset (Fin w)) (x : Fin w) :
    x ∈ X ↔ ((endCuts X).filter (· ≤ x.val)).length % 2 = 1 := by sorry

end CatalyticNC2
