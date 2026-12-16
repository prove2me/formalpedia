-- Prove2me | Theorems.hex_d9.hex_14.Thm_Sublemma_MO_mo_455425
-- name    : Sublemma.MO.mo_455425
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:52.344833+00:00
-- url     : https://prove2.me/theorems/d91476bf-1f06-5965-9caf-bcb24f238c3c
-- title:
--   Two polynomial bijections of the real line
-- statement:
--   Show that $x\mapsto x+1$ and $x\mapsto x^{101}+x^3+17$ are both bijections $\mathbb R\to\mathbb R$.
-- source:
--   https://mathoverflow.net/questions/455425

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_455425 : Function.Bijective (fun x : ℝ => x + 1) ∧
    Function.Bijective (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by sorry
end Sublemma.MO
