-- Prove2me | Theorems.hex_5f.hex_19.Thm_ColomboGeneralK2_Odd_groupedPairMatrix_eq_groupedSelectedPairMatrix
-- name    : ColomboGeneralK2.Odd.groupedPairMatrix_eq_groupedSelectedPairMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:10.775251+00:00
-- url     : https://prove2.me/theorems/5f19a31e-b48b-5216-99f1-2dcd3c60b9ba
-- title:
--   Odd: grouped Pair Matrix eq grouped Selected Pair Matrix
-- statement:
--   The generic grouped matrix in the paper-facing signature is the same
--   matrix as the vector-based grouped matrix used by the shuffle proof.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L133-L145
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L133-L145

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.Odd.groupedPairMatrix_eq_groupedSelectedPairMatrix
    {R I : Type*} {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (t : Fin m → I) :
    Odd.groupedPairMatrix Z t =
      groupedSelectedPairMatrix Z (List.Vector.ofFn t) := by sorry
