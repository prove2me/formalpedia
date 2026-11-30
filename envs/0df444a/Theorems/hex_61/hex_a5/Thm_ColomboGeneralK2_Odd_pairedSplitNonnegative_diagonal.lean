-- Prove2me | Theorems.hex_61.hex_a5.Thm_ColomboGeneralK2_Odd_pairedSplitNonnegative_diagonal
-- name    : ColomboGeneralK2.Odd.pairedSplitNonnegative_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:29:27.650446+00:00
-- url     : https://prove2.me/theorems/61a5d495-4f66-51be-8c7e-17eb86e3b15c
-- title:
--   Odd: paired Split Nonnegative diagonal
-- statement:
--   The diagonal form of the paired-split closure lemma.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPairedSplitLimit.lean#L142-L146
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPairedSplitLimit.lean#L142-L146

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open Filter
open scoped BigOperators Topology
noncomputable section

theorem ColomboGeneralK2.Odd.pairedSplitNonnegative_diagonal
    {m : Nat} {r : Nat} {x : Fin (2 * m) → Real} {t : Fin m → Real}
    (hSplit : PairedSplitNonnegative r x) (ht : StrictMono t) :
    0 ≤ splitDet r x t t := by sorry
