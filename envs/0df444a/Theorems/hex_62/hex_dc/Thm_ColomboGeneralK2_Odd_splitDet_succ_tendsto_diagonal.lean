-- Prove2me | Theorems.hex_62.hex_dc.Thm_ColomboGeneralK2_Odd_splitDet_succ_tendsto_diagonal
-- name    : ColomboGeneralK2.Odd.splitDet_succ_tendsto_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:01.613034+00:00
-- url     : https://prove2.me/theorems/62dc3ce4-5661-500b-bc55-9c33f5761dd1
-- title:
--   Odd: split Det succ tendsto diagonal
-- statement:
--   For positive exponents the same right shift is an ordinary continuous
--   specialization of the split determinant.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPairedSplitLimit.lean#L88-L110
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPairedSplitLimit.lean#L88-L110

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open Filter
open scoped BigOperators Topology
noncomputable section

theorem ColomboGeneralK2.Odd.splitDet_succ_tendsto_diagonal {m r : Nat} (x : Fin (2 * m) → Real)
    (t : Fin m → Real) :
    Tendsto
      (fun ε : Real =>
        splitDet (r + 1) x t (fun q => t q + ε))
      (𝓝[>] 0) (𝓝 (splitDet (r + 1) x t t)) := by sorry
