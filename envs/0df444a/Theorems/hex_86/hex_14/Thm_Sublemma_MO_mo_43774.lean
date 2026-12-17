-- Prove2me | Theorems.hex_86.hex_14.Thm_Sublemma_MO_mo_43774
-- name    : Sublemma.MO.mo_43774
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:00:46.777436+00:00
-- url     : https://prove2.me/theorems/8614f623-c496-525d-92ab-8702298360fd
-- title:
--   Representations of n by 2x^2 + y^2 + z^2 with x, y, z all integers or all half-integers
-- statement:
--   # Representations of n by 2x^2 + y^2 + z^2 with x, y, z all integers or all half-integers
--
--   Let `r(n)` be the number of triples `(x, y, z)` that are all integers or all half-integers
--   (odd integers divided by 2) with `2x^2 + y^2 + z^2 = n`. Writing the half-integer triples as
--   `(a/2, b/2, c/2)` with `a, b, c` odd, they correspond to the odd solutions of
--   `2a^2 + b^2 + c^2 = 4n`. In the code the integer solutions are counted in the box
--   `|x|, |y|, |z| <= sqrt n` and the half-integer ones in the box `|a|, |b|, |c| <= sqrt (4n)` (oddness is
--   `% 2 = 1`); these boxes contain every solution.
--
--   The question asks for an exact formula for `r(n)`. This formalizes only a finite part: the values
--   `r(1), ..., r(20) = 12, 6, 24, 12, 24, 8, 48, 6, 36, 24, 24, 24, 72, 0, 48, 12, 48, 30, 72, 24` (in particular
--   `r(14) = 0`). The closed formula is not formalized.
--
--   Source: https://mathoverflow.net/questions/43774
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/43774

import Mathlib
import Definitions.hex_89.hex_15.Def_Sublemma_Rem_mo_43774

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_43774 : (List.range 20).map (fun i => r (i + 1)) =
    [12, 6, 24, 12, 24, 8, 48, 6, 36, 24, 24, 24, 72, 0, 48, 12, 48, 30, 72, 24] := by sorry
end Sublemma.MO
