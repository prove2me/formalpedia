-- Prove2me | Theorems.hex_cd.hex_6e.Thm_Sublemma_MO_mo_236806
-- name    : Sublemma.MO.mo_236806
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:47.508542+00:00
-- url     : https://prove2.me/theorems/cd6ee7ec-f65b-5cc7-8817-6beea711ecde
-- title:
--   Normalizing a finite reciprocal product
-- statement:
--   For $N\ge0$ and complex $z$, show that $\prod_{t=1}^N(2-z^t)^{-1}=\bigl(2^{N+1}\prod_{j=0}^N(1-z^j/2)\bigr)^{-1}$ with the usual Lean convention $0^{-1}=0$. Prove equality of all iterated derivatives of the corresponding real functions.
-- source:
--   https://mathoverflow.net/questions/236806

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_236806 : ∀ N : ℕ,
    (∀ z : ℂ, ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t)) =
      1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : ℂ) * z ^ j))) ∧
    (∀ k : ℕ, iteratedDeriv k (fun z : ℝ => ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t))) =
      iteratedDeriv k (fun z : ℝ =>
        1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : ℝ) * z ^ j)))) := by sorry
end Sublemma.MO
