-- Prove2me | Theorems.hex_68.hex_b5.Thm_Sublemma_MO_mo_169218
-- name    : Sublemma.MO.mo_169218
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:35:32.878206+00:00
-- url     : https://prove2.me/theorems/68b5996a-d42c-5bd0-bd35-af7aacbd9767
-- title:
--   On the comparison of Egyptian fractions of two kinds
-- statement:
--   # On the comparison of Egyptian fractions of two kinds
--
--   Source: https://mathoverflow.net/questions/169218
--   Credit: @zarnab222-dev
--
--   The source considers S(n), the set of n-tuples of positive integers a_1 <= a_2 <= ... <= a_n with
--   1/a_1 + ... + 1/a_n = 1, lists S(3) = {(3,3,3), (2,3,6), (2,4,4)}, so |S(3)| = 3, and states that
--   similarly |S(4)| = 14. These two values are stated here. Tuples are modelled as nested pairs of
--   natural numbers with the first entry positive (positivity of the others follows from the order),
--   and the reciprocal sum is computed in the rationals. Cardinalities are Set.ncard.
-- source:
--   https://mathoverflow.net/questions/169218

import Mathlib
import Definitions.hex_35.hex_4c.Def_Sublemma_Rem_mo_169218

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_169218 : S3.ncard = 3 ∧ S4.ncard = 14 := by sorry
end Sublemma.MO
