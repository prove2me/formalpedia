-- Prove2me | Theorems.hex_58.hex_09.Thm_Sublemma_MO_mo_356257
-- name    : Sublemma.MO.mo_356257
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:24.095025+00:00
-- url     : https://prove2.me/theorems/5809224c-b276-5de4-833c-173c3987e8e8
-- title:
--   Two zero patterns in a 2×2 matrix
-- statement:
--   # Two zero patterns in a 2×2 matrix
--
--   For n=m=2 and k=2 in the question, the zero pattern matters: a zero row
--   forces determinant zero, while zero diagonal entries give determinant -ab
--   and full rank exactly when both remaining entries are nonzero. We formalize
--   these deterministic facts; no probability calculation is asserted.
--
--   Source: https://mathoverflow.net/questions/356257
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/356257

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_356257 : ∀ a b : ℝ,
    Matrix.det !![(0:ℝ), 0; a, b] = 0 ∧
    Matrix.det !![(0:ℝ), a; b, 0] = -a * b ∧
    (Matrix.det !![(0:ℝ), a; b, 0] ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0) := by sorry
end Sublemma.MO
