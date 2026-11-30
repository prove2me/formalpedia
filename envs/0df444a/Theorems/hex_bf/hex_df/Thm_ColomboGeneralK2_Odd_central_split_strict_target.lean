-- Prove2me | Theorems.hex_bf.hex_df.Thm_ColomboGeneralK2_Odd_central_split_strict_target
-- name    : ColomboGeneralK2.Odd.central_split_strict_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:41.47454+00:00
-- url     : https://prove2.me/theorems/bfdf8d39-59a1-468c-9756-ceb7fdfa837a
-- title:
--   Odd: central split strict target
-- statement:
--   The frozen central strictness target is discharged by
--   `central_split_strict`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralStrictness.lean#L102-L106
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralStrictness.lean#L102-L106

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_0c.hex_78.Def_ColomboGeneralK2_OddCentralStrictness
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.Odd.central_split_strict_target {m r : Nat} {x : Fin (2 * m) → Real}
    (hm : 0 < m) (hmr : m - 1 ≤ r) (hx : StrictMono x) :
    CentralSplitStrictTarget r x := by sorry
