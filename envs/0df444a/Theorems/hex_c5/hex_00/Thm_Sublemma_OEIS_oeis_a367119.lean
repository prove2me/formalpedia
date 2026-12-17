-- Prove2me | Theorems.hex_c5.hex_00.Thm_Sublemma_OEIS_oeis_a367119
-- name    : Sublemma.OEIS.oeis_a367119
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:36:03.743486+00:00
-- url     : https://prove2.me/theorems/c5001e8a-380e-581c-b7cd-98ab6dae1414
-- title:
--   A367119: edges formed by all chords of a subdivided triangle
-- statement:
--   # A367119: edges formed by all chords of a subdivided triangle
--
--   Source: https://oeis.org/A367119 (offset zero).
--   Sequence and conjecture: Scott R. Shannon and N. J. A. Sloane, November 2023.
--   Formalization: 7fff-zip with Codex (gpt-6-astra).
--
--   We use the finite incidence model of the arrangement in general position.
--   There are three corner points and n interior points on each of the three sides.
--   The side indexed by i is opposite corner i. A proper chord is an unordered
--   pair of points not lying on a single side. An interior crossing is an unordered
--   four-set with no three points on one side: the diagonals of its convex
--   quadrilateral are the unique crossing pair. General position says that
--   these crossings are distinct and no third chord passes through one.
--
--   The boundary contributes 3*n+3 edges. Each proper chord contributes its first
--   piece and one further piece for each crossing on it. Thus counting the
--   boundary points, proper chords, and two incidences per crossing counts
--   exactly the edges of the subdivided planar drawing. The equilateral shape
--   and the particular positions of the side points do not affect these incidences.
--   The definitions below enumerate these finite sets; they do not assume a
--   formula for their cardinalities.
-- source:
--   https://oeis.org/A367119 (offset zero).

import Mathlib
import Definitions.hex_64.hex_e0.Def_Sublemma_Rem_oeis_a367119

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a367119 : ∀ n : ℕ,
    (a n : ℚ) = (3 / 2 : ℚ) * (3 * (n : ℚ)^4 + 4 * (n : ℚ)^3 +
      3 * (n : ℚ)^2 + 4 * (n : ℚ) + 2) := by sorry
end Sublemma.OEIS
