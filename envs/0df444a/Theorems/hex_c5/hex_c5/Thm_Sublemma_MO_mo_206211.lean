-- Prove2me | Theorems.hex_c5.hex_c5.Thm_Sublemma_MO_mo_206211
-- name    : Sublemma.MO.mo_206211
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:19.051523+00:00
-- url     : https://prove2.me/theorems/c5c5ec5f-8265-5454-bcfc-f79b5796fd7e
-- title:
--   Orthogonal partners for a bilinear form over F₂
-- statement:
--   # Orthogonal partners for a bilinear form over F₂
--   The question asks about subspaces on which a bilinear form vanishes. For
--   the standard dot product on F₂², vectors orthogonal to a fixed nonzero
--   vector are mutually linearly dependent: their determinant vanishes. The
--   last clause gives a nonzero vector orthogonal to itself.
--
--   Source: https://mathoverflow.net/questions/206211
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/206211

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_206211 : (∀ a b c d e f : ZMod 2, (a ≠ 0 ∨ b ≠ 0) →
    a*c+b*d=0 → a*e+b*f=0 → c*f-d*e=0) ∧
    ((1:ZMod 2)*1 + 1*1 = 0) := by sorry
end Sublemma.MO
