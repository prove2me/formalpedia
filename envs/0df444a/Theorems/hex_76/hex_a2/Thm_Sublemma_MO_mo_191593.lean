-- Prove2me | Theorems.hex_76.hex_a2.Thm_Sublemma_MO_mo_191593
-- name    : Sublemma.MO.mo_191593
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:16.200988+00:00
-- url     : https://prove2.me/theorems/76a24ae4-d290-5ea7-892d-82022b455a15
-- title:
--   Orthogonal Latin squares of order ten
-- statement:
--   Construct two Latin squares of order ten whose superposition gives a distinct ordered pair in each of the 100 positions.
-- source:
--   https://mathoverflow.net/questions/191593

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Definitions.hex_af.hex_8e.Def_Sublemma_Defs_mo_191593

set_option autoImplicit false

open Sublemma.Defs.mo_191593
open Problem

namespace Sublemma.MO
theorem mo_191593 : ∃ L M : Fin 10 → Fin 10 → Fin 10, IsLatin L ∧ IsLatin M ∧ Orthogonal L M := by sorry
end Sublemma.MO
