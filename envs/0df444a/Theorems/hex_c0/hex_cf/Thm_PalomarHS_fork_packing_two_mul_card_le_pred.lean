-- Prove2me | Theorems.hex_c0.hex_cf.Thm_PalomarHS_fork_packing_two_mul_card_le_pred
-- name    : PalomarHS.fork_packing_two_mul_card_le_pred
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:35.914159+00:00
-- url     : https://prove2.me/theorems/c0cf081a-7e20-51db-94c1-2841ee6689f8
-- title:
--   Palomar HS: fork packing two mul card le pred
-- statement:
--   The Palomar HS construction uses the fork packing two mul card le pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L79-L85
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L79-L85

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory

theorem PalomarHS.fork_packing_two_mul_card_le_pred
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    2 * P.card ≤ k - 1 := by sorry
