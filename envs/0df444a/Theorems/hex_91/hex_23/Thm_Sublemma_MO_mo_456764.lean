-- Prove2me | Theorems.hex_91.hex_23.Thm_Sublemma_MO_mo_456764
-- name    : Sublemma.MO.mo_456764
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:57.381929+00:00
-- url     : https://prove2.me/theorems/91233fcf-0dad-5c97-acf2-dfe6129c3830
-- title:
--   Integrality of two Bernoulli expressions
-- statement:
--   Show that $a^{k+1}(a^{2k}-1)B_{2k}/(2k)$ is an integer for every integer $a$ and $k\in\{1,2\}$, where $B_j$ is the $j$th Bernoulli number.
-- source:
--   https://mathoverflow.net/questions/456764

import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_456764 : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ a : ℤ, ∃ m : ℤ,
    (a : ℚ) ^ (k + 1) * ((a : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) : ℚ) / (2 * k : ℚ) = m := by sorry
end Sublemma.MO
