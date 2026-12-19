-- Prove2me | Theorems.hex_5d.hex_f1.Thm_Sublemma_MO_mo_253180
-- name    : Sublemma.MO.mo_253180
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:36:25.950549+00:00
-- url     : https://prove2.me/theorems/5df18e6d-f91b-5592-8f13-4b313fcb0163
-- title:
--   Smallest group with a large independent set
-- statement:
--   # Smallest group with a large independent set
--
--   Source: https://mathoverflow.net/questions/253180
--   Credit: @petepp2
--
--   Call `S = {s₁, …, s_k}` in a group independent if there are no `i` and `t ∈ {1, …, k}` with
--   `s_i^t = b₁ b₂ ⋯ b_t`, where `b₁, …, b_t ∈ S` are not all equal to `s_i`. There is a finite
--   group of order `O(k⁵)` containing such a set of size `k`. Can the bound be improved to `O(k)` or
--   `O(k²)`?
--
--   We state the positive answer for the bound `O(k²)`: for every `k ≥ 1` there is a finite group of
--   order at most `C k²` containing an independent set of `k` distinct elements.
-- source:
--   https://mathoverflow.net/questions/253180

import Mathlib
import Definitions.hex_67.hex_56.Def_Sublemma_Rem_mo_253180

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_253180 : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ (G : Type) (_ : Group G) (_ : Fintype G)
    (s : Fin k → G), Indep s ∧ (Fintype.card G : ℝ) ≤ C * (k : ℝ) ^ 2 := by sorry
end Sublemma.MO
