-- Prove2me | Theorems.hex_c7.hex_54.Thm_Sublemma_MO_mo_145807
-- name    : Sublemma.MO.mo_145807
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:18.604277+00:00
-- url     : https://prove2.me/theorems/c7549230-6d49-5982-b6dc-af00796d6b1a
-- title:
--   Derivatives of polynomials majorized by `max(1, |x|^d)`
-- statement:
--   # Derivatives of polynomials majorized by `max(1, |x|^d)`
--
--   Source: https://mathoverflow.net/questions/145807 (CC BY-SA 4.0).
--
--   Suppose `p` is a real polynomial with `|p(x)| ≤ max(1, |x|^d)` for all real `x`. How large can `|p'(1)|`
--   be? The asker conjectures `|p'(1)| = O(d)` (the optima for `d = 0, 1, 2` are `0, 1, 1 + √2`).
--
--   We state the conjecture: one constant `C` with `|p'(1)| ≤ C d` for all `d` and all such `p`.
--
--   Formalization notes:
--   * For `d = 0` the hypothesis forces `p` to be constant, so the bound `C · 0` is the right one there.
-- source:
--   https://mathoverflow.net/questions/145807 (CC BY-SA 4.0).

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_145807 : ∃ C : ℝ, ∀ d : ℕ, ∀ p : Polynomial ℝ,
    (∀ x : ℝ, |p.eval x| ≤ max 1 (|x| ^ d)) → |p.derivative.eval 1| ≤ C * d := by sorry
end Sublemma.MO
