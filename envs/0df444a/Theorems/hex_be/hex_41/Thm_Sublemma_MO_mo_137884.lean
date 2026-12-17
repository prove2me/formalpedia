-- Prove2me | Theorems.hex_be.hex_41.Thm_Sublemma_MO_mo_137884
-- name    : Sublemma.MO.mo_137884
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:35:28.602304+00:00
-- url     : https://prove2.me/theorems/be41c377-68ca-5863-8754-fb87333fefaf
-- title:
--   A six-vertex diagonal projection of the cube
-- statement:
--   # A six-vertex diagonal projection of the cube
--
--   Source: https://mathoverflow.net/questions/137884
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   This checks the diagonal viewing direction for the cube example.
--   The coordinates (x-z,y-z) identify projection along the body
--   diagonal. Its corner images consist of six exposed vertices plus
--   the origin, which is the midpoint of two opposite vertices.
-- source:
--   https://mathoverflow.net/questions/137884

import Mathlib
import Definitions.hex_3a.hex_cd.Def_Sublemma_Rem_mo_137884

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_137884 :
    images = insert (0,0) candidates ∧ candidates.card = 6 ∧
    (∀ v ∈ candidates, ∃ u ∈ weights, ∀ p ∈ images,
      p ≠ v → supports u p < supports u v) ∧
    (1,0) ∈ candidates ∧ (-1,0) ∈ candidates := by sorry
end Sublemma.MO
