-- Prove2me | Theorems.hex_bf.hex_74.Thm_ColomboGeneralK2_Odd_central_split_strict
-- name    : ColomboGeneralK2.Odd.central_split_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:36.666306+00:00
-- url     : https://prove2.me/theorems/bf74aec3-6132-4c51-a513-57da9e76813a
-- title:
--   Odd: central split strict
-- statement:
--   The grouped split determinant is strictly positive in the central
--   simplex.  Grouping the first and last `m` rows with the already-grouped
--   columns is a simultaneous reindexing, hence contributes no sign.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralStrictness.lean#L57-L98
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralStrictness.lean#L57-L98

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_0c.hex_78.Def_ColomboGeneralK2_OddCentralStrictness
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.Odd.central_split_strict {m r : Nat} {x : Fin (2 * m) → Real}
    {t : Fin m → Real} (_hm : 0 < m) (hmr : m - 1 ≤ r)
    (hx : StrictMono x) (ht : t ∈ centralSimplex x) :
    0 < (groupedSplitMatrix r x t).det := by sorry
