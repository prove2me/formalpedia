-- Prove2me | Theorems.hex_98.hex_7e.Thm_Sublemma_MO_mo_412023
-- name    : Sublemma.MO.mo_412023
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:43:59.073904+00:00
-- url     : https://prove2.me/theorems/987ef759-1426-53b9-9335-d7847fa085cb
-- title:
--   The derived series of an abelian group
-- statement:
--   In a commutative group $G$, an element belongs to the $k$th term of the derived series for $k\ge1$ if and only if it is the identity.
-- source:
--   https://mathoverflow.net/questions/412023

import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_412023 : ∀ (G : Type*) [CommGroup G] (k : ℕ), 1 ≤ k → ∀ x : G,
    x ∈ derivedSeries G k ↔ x = 1 := by sorry
end Sublemma.MO
