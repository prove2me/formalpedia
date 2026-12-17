-- Prove2me | Theorems.hex_87.hex_d7.Thm_Sublemma_OEIS_oeis_a350417
-- name    : Sublemma.OEIS.oeis_a350417
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:41.508128+00:00
-- url     : https://prove2.me/theorems/87d7f1e5-ad39-5961-8e4f-737d74997c5e
-- title:
--   OEIS A350417
-- statement:
--   # OEIS A350417
--
--   The maximum number of rows of width `n` obtainable by stacking distinct squares
--   of sizes from `1` through `n`, with no voids or overhangs. The listed terms are
--   conjectured from drawings.
-- source:
--   https://oeis.org/A350417

import Mathlib
import Definitions.hex_dc.hex_98.Def_Sublemma_Rem_oeis_A350417

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a350417 : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 5 ∧ a 5 = 7 := by sorry
end Sublemma.OEIS
