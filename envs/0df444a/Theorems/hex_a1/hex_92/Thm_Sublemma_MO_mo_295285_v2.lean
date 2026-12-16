-- Prove2me | Theorems.hex_a1.hex_92.Thm_Sublemma_MO_mo_295285_v2
-- name    : Sublemma.MO.mo_295285_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:04.598687+00:00
-- url     : https://prove2.me/theorems/a192d533-4444-5e81-a19c-e8e0ce3d4c62
-- title:
--   Orbit counts for factorizations in S₅
-- statement:
--   For the seven specified representatives in $S_5$ of types $1^5,2\,1^3,2^2\,1,3\,1^2,3\,2,4\,1,5$, count ordered factorizations $\pi=\sigma\tau$ by the number of orbits of the generated group. For one through five orbits in order, verify the rows $(24,50,35,10,1)$, $(48,52,18,2,0)$, $(80,36,4,0,0)$, $(72,42,6,0,0)$, $(108,12,0,0,0)$, $(96,24,0,0,0)$ and $(120,0,0,0,0)$.
-- source:
--   https://mathoverflow.net/questions/295285

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Definitions.hex_de.hex_ec.Def_Sublemma_Defs_mo_295285

set_option autoImplicit false

open Sublemma.Defs.mo_295285
open Equiv

namespace Sublemma.MO
theorem mo_295285_v2 : ∀ (r : Fin 7) (k : Fin 5), factCount (rep r) (k.val + 1) = table r k := by sorry
end Sublemma.MO
