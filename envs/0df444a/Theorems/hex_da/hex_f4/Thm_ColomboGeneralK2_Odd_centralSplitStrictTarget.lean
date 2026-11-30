-- Prove2me | Theorems.hex_da.hex_f4.Thm_ColomboGeneralK2_Odd_centralSplitStrictTarget
-- name    : ColomboGeneralK2.Odd.centralSplitStrictTarget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:23:02.314719+00:00
-- url     : https://prove2.me/theorems/daf43174-7074-5eba-8ba8-d0355f638707
-- title:
--   Odd: central Split Strict Target
-- statement:
--   Camel-case spelling of the central strictness target theorem.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralStrictness.lean#L109-L112
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralStrictness.lean#L109-L112

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_0c.hex_78.Def_ColomboGeneralK2_OddCentralStrictness
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.Odd.centralSplitStrictTarget {m r : Nat} {x : Fin (2 * m) → Real}
    (hm : 0 < m) (hmr : m - 1 ≤ r) (hx : StrictMono x) :
    CentralSplitStrictTarget r x := by sorry
