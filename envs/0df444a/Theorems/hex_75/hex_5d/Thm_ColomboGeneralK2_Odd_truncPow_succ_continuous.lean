-- Prove2me | Theorems.hex_75.hex_5d.Thm_ColomboGeneralK2_Odd_truncPow_succ_continuous
-- name    : ColomboGeneralK2.Odd.truncPow_succ_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:56.857656+00:00
-- url     : https://prove2.me/theorems/755d74af-c8f6-5a33-8a41-89e152a9e236
-- title:
--   Odd: trunc Pow succ continuous
-- statement:
--   Positive-exponent strict truncated powers are continuous.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPairedSplitLimit.lean#L21-L30
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPairedSplitLimit.lean#L21-L30

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open Filter
open scoped BigOperators Topology
noncomputable section

theorem ColomboGeneralK2.Odd.truncPow_succ_continuous (r : Nat) :
    Continuous (fun y : Real => truncPow (r + 1) y) := by sorry
