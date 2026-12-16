-- Prove2me | Theorems.hex_4c.hex_37.Thm_Sublemma_MO_mo_332885
-- name    : Sublemma.MO.mo_332885
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:38.599782+00:00
-- url     : https://prove2.me/theorems/4c371a59-ae8b-520a-bb13-6273c58cee10
-- title:
--   Norm minus one in two quadratic rings
-- statement:
--   The element $1+\sqrt 2$ of $\mathbb Z[\sqrt 2]$ has norm $-1$, while no element of $\mathbb Z[\sqrt 3]$ has norm $-1$.
-- source:
--   https://mathoverflow.net/questions/332885

import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_332885 : (∃ z : ℤ√2, z = ⟨1, 1⟩ ∧ Zsqrtd.norm z = -1) ∧
    (∀ z : ℤ√3, Zsqrtd.norm z ≠ -1) := by sorry
end Sublemma.MO
