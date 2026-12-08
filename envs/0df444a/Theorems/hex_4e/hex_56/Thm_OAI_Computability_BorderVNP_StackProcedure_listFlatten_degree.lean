-- Prove2me | Theorems.hex_4e.hex_56.Thm_OAI_Computability_BorderVNP_StackProcedure_listFlatten_degree
-- name    : OAI.Computability.BorderVNP.StackProcedure.listFlatten_degree
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T19:18:01.681539+00:00
-- url     : https://prove2.me/theorems/4e56e9f9-28db-5ce3-adf1-9d2116375bd4
-- title:
--   Flattening encoded lists has a clock polynomial of degree at most five
-- statement:
--   For every element encoding as a list of bits and every default element, the physical stack procedure that flattens a nested list has clock polynomial of natural degree at most five.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CellCQFListFlattenCost.lean#L30

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
-- Reduced names in polynomial degree certificates.
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.StackProcedure
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
theorem listFlatten_degree {α : Type} (ea : α → List Bool) (d : α) :
    (listFlatten ea d).bound.natDegree ≤ 5 := by sorry
end OAI.Computability.BorderVNP.StackProcedure
