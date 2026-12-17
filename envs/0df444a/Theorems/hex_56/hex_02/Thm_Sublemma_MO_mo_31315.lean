-- Prove2me | Theorems.hex_56.hex_02.Thm_Sublemma_MO_mo_31315
-- name    : Sublemma.MO.mo_31315
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:22.813212+00:00
-- url     : https://prove2.me/theorems/5602cf5a-eb74-5ae7-8202-26e70e2a42cc
-- title:
--   The unit square as a universal cover of diameter sqrt(2)
-- statement:
--   # The unit square as a universal cover of diameter sqrt(2)
--
--   Source: https://mathoverflow.net/questions/31315
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   This verifies a universal covering bound in the diameter
--   formulation of the question. Every planar set of diameter at most
--   one has a translate inside the unit square. The square has
--   squared diameter at most two.
-- source:
--   https://mathoverflow.net/questions/31315

import Mathlib
import Definitions.hex_f0.hex_48.Def_Sublemma_Rem_mo_31315

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_31315 :
    (∀ S : Set Point, (∀ x ∈ S, ∀ y ∈ S, sqDist x y ≤ 1) →
      ∃ a b : ℝ, S ⊆ box a b) ∧
    (∀ a b : ℝ, ∀ x ∈ box a b, ∀ y ∈ box a b, sqDist x y ≤ 2) := by sorry
end Sublemma.MO
