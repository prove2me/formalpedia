-- Prove2me | Theorems.hex_4b.hex_b7.Thm_Sublemma_MO_mo_308307
-- name    : Sublemma.MO.mo_308307
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:20.78195+00:00
-- url     : https://prove2.me/theorems/4bb7ee80-bf98-52b9-ad9e-3b576913a8cb
-- title:
--   An obstruction to a smooth lattice pentagon
-- statement:
--   Prove that some $k\ge3$ admits no convex lattice $k$-gon with distinct cyclic vertices, primitive edges and determinant one for each consecutive pair of directed edges.
-- source:
--   https://mathoverflow.net/questions/308307

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Definitions.hex_08.hex_d0.Def_Sublemma_Defs_mo_308307

set_option autoImplicit false

open Sublemma.Defs.mo_308307
open Problem

namespace Sublemma.MO
theorem mo_308307 : ¬ ∀ k : ℕ, 3 ≤ k → ∃ v : ZMod k → ℤ × ℤ, IsSmoothUnitEdgePolygon v := by sorry
end Sublemma.MO
