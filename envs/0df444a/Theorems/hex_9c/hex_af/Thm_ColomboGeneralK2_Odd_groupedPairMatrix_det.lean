-- Prove2me | Theorems.hex_9c.hex_af.Thm_ColomboGeneralK2_Odd_groupedPairMatrix_det
-- name    : ColomboGeneralK2.Odd.groupedPairMatrix_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:11.045232+00:00
-- url     : https://prove2.me/theorems/9cafd115-5f3d-5f43-9f21-6128edcc1c54
-- title:
--   Odd: grouped Pair Matrix det
-- statement:
--   Paper-facing grouped/paired determinant relation, now connected directly
--   to `Odd.groupedPairMatrix` from the frozen analytic signatures.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L203-L209
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L203-L209

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.Odd.groupedPairMatrix_det {R I : Type*} [CommRing R] {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (t : Fin m → I) :
    (Odd.groupedPairMatrix Z t).det =
      (-1 : R) ^ (m.choose 2) *
        (selectedPairMatrix Z (List.Vector.ofFn t)).det := by sorry
