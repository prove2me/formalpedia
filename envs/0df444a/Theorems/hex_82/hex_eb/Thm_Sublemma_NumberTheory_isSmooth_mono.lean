-- Prove2me | Theorems.hex_82.hex_eb.Thm_Sublemma_NumberTheory_isSmooth_mono
-- name    : Sublemma.NumberTheory.isSmooth_mono
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T16:15:49.736664+00:00
-- url     : https://prove2.me/theorems/82eb67af-2cc4-51fa-97cb-25b5817b8d78
-- title:
--   Monotonicity of y-smoothness in cutoff
-- statement:
--   If $m$ is $y$-smooth and $y \le z$, then $m$ is $z$-smooth.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/NumberTheory/SmoothNumbers.lean

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Definitions.hex_8d.hex_96.Def_Sublemma_NumberTheory_IsSmooth

namespace Sublemma.NumberTheory
lemma isSmooth_mono {y z : ℝ} (hyz : y ≤ z) {m : ℕ} (h : IsSmooth y m) : IsSmooth z m := by sorry
end Sublemma.NumberTheory
