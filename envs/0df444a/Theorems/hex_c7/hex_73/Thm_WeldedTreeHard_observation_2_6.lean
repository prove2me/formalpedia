-- Prove2me | Theorems.hex_c7.hex_73.Thm_WeldedTreeHard_observation_2_6
-- name    : WeldedTreeHard.observation_2_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:27.23536+00:00
-- url     : https://prove2.me/theorems/c773c017-feca-53da-ac98-b35ba781b53b
-- title:
--   Observation 2.6 — ‖|A⟩ − |A′⟩‖ ≤ √(b/c) and ‖pCF(|A⟩,|I⟩) − pCF(|A′⟩,|I⟩)‖ ≤ 2√(b/c)
-- statement:
--   Let $A,A'$ be finite sets of orthonormal basis labels with $|A|,|A'|\ge c>0$ and $|(A\cup A')\setminus(A\cap A')|\le b$, and $|A\rangle,|A'\rangle$ their normalized uniform superpositions. Then $\||A\rangle-|A'\rangle\|\le\sqrt{b/c}$, and for every basis state $|I\rangle$ orthogonal to $|A\rangle$ and $|A'\rangle$, $\|pCF(|A\rangle,|I\rangle)-pCF(|A'\rangle,|I\rangle)\|\le2\sqrt{b/c}$.
--
--   Differences from the source:
--   - generalization: "any database basis state |I⟩" → any basis state |I⟩ of a finite orthonormal basis X; reason: the paper's labels are databases (X = I_N is a special case); the statement uses only orthonormality
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Observation 2.6, p. 8

import Mathlib
import Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Observation 2.6** (Miloschewsky–Podder, arXiv:2609.20651v1, Observation 2.6, p. 8). Consider two finite
sets `A, A'` of orthonormal basis labels such that `|A|, |A'| ≥ c > 0` and `|(A ∪ A') \ (A ∩ A')| ≤ b`.
Letting `|A⟩` and `|A'⟩` denote the normalized uniform superpositions over the sets,
`‖|A⟩ − |A'⟩‖ ≤ √(b/c)`. Furthermore, for any database basis state `|I⟩` which is orthogonal to `|A⟩` and
`|A'⟩`, `‖pCF(|A⟩, |I⟩) − pCF(|A'⟩, |I⟩)‖ ≤ 2√(b/c)`.

**Formalization Note.** The basis labels are the elements of any finite type `X` (databases in the
paper's use); `pCF` is the published compression primitive (p. 7); `‖·‖` on operators is the operator
norm. -/
theorem observation_2_6 {X : Type*} [Fintype X] [DecidableEq X] (A A' : Finset X) (b c : ℝ)
    (hc : 0 < c) (hA : c ≤ A.card) (hA' : c ≤ A'.card) (hb : (((A ∪ A') \ (A ∩ A')).card : ℝ) ≤ b) :
    ‖unifState A - unifState A'‖ ≤ Real.sqrt (b / c) ∧
      ∀ I : X, inner ℂ (WeldedPath.ket I) (unifState A) = 0 →
        inner ℂ (WeldedPath.ket I) (unifState A') = 0 →
        ‖pCF (unifState A) (WeldedPath.ket I) - pCF (unifState A') (WeldedPath.ket I)‖ ≤
          2 * Real.sqrt (b / c) := by sorry

end WeldedTreeHard
