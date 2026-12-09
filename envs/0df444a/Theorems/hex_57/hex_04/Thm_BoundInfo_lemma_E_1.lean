-- Prove2me | Theorems.hex_57.hex_04.Thm_BoundInfo_lemma_E_1
-- name    : BoundInfo.lemma_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:33.082406+00:00
-- url     : https://prove2.me/theorems/570457f6-4361-5201-b370-2e624f8b57ed
-- title:
--   Lemma E.1: $\det(aA+bB)=ab/36$; nonnegative rank-one members of $\mathrm{span}\{A,B\}$ are positive multiples of $A$ or $B$
-- statement:
--   For all real $a,b$, $\det(aA+bB)=ab/36$. Consequently, if $aA+bB$ is nonzero, entrywise nonnegative and of rank one, then it equals $cA$ or $cB$ for some $c>0$.
--
--   Differences from the source: none.
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Lemma E.1, p. 11

import Mathlib
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Lemma E.1 (Nonnegative rank-one matrices in the span of `A, B`), arXiv:2607.25838v2, p. 11:
for all real `a, b`, `det(aA + bB) = ab/36`; consequently, if `aA + bB` is nonzero, entrywise
nonnegative and of rank one, then it is a positive multiple of `A` or of `B`. -/
theorem lemma_E_1 :
    (∀ a b : ℝ, (a • matA + b • matB).det = a * b / 36) ∧
    (∀ a b : ℝ, a • matA + b • matB ≠ 0 → (∀ i j, 0 ≤ (a • matA + b • matB) i j) →
      (a • matA + b • matB).rank = 1 →
      (∃ c : ℝ, 0 < c ∧ a • matA + b • matB = c • matA) ∨
        (∃ c : ℝ, 0 < c ∧ a • matA + b • matB = c • matB)) := by sorry

end BoundInfo
