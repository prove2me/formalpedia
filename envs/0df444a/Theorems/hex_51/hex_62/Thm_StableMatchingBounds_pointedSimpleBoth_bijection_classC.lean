-- Prove2me | Theorems.hex_51.hex_62.Thm_StableMatchingBounds_pointedSimpleBoth_bijection_classC
-- name    : StableMatchingBounds.pointedSimpleBoth_bijection_classC
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:48:47.152433+00:00
-- url     : https://prove2.me/theorems/5162549d-75ef-544b-b43a-e3a01312aac5
-- title:
--   Bijection from doubly simple pointed matchings to class C
-- statement:
--   Fix an instance and an outward direction $d$. A pointed matching is a rotation downset with a distinguished man. In a direction, simple means first support size two, and class C additionally requires second support size three. There is a bijection
--
--   $$
--   \{(D,m):m\text{ is simple in both directions at }D\}\ \simeq\
--   \{(D,m):m\in C_d(D)\}
--   $$
--
--   preserving the distinguished man. **Formalization Note.** The standalone theorem for Lemma 5.11 packages the existing equivalence and its point preservation.
-- source:
--   Underlying Lean definition for the supplemental theorem: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/PointedMatching.lean#L445-L476
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Lemma 5.11 (supplemental theorem from an existing definition), PDF page 31, https://arxiv.org/pdf/2611.06604v1#page=31

import Mathlib
import Definitions.hex_17.hex_52.Def_StableMatchingBounds_BasicSavings_PointedMatching

open StableMatching StableMatchingBounds

theorem StableMatchingBounds.pointedSimpleBoth_bijection_classC {n : ℕ}
    (smp : SMP n) (dir : OutwardDirection) :
    ∃ e : {p : PointedMatching smp // p.IsSimpleBoth} ≃
        {p : PointedMatching smp // p.2 ∈ classC p.1 dir},
      ∀ p, (e p).val.2 = p.val.2 := by sorry
