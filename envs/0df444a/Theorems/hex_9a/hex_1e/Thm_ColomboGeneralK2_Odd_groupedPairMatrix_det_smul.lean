-- Prove2me | Theorems.hex_9a.hex_1e.Thm_ColomboGeneralK2_Odd_groupedPairMatrix_det_smul
-- name    : ColomboGeneralK2.Odd.groupedPairMatrix_det_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:21:29.619504+00:00
-- url     : https://prove2.me/theorems/9a1e091d-01f3-53c2-a482-6f8740fc8556
-- title:
--   Odd: grouped Pair Matrix det smul
-- statement:
--   The paper-facing grouped determinant has the same variable-permutation
--   invariance.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L276-L281
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L276-L281

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.groupedPairMatrix_det_smul {m : Nat} {I R : Type*} [CommRing R]
    (Z : I → Fin (2 * m) → Fin 2 → R) (t : Fin m → I)
    (σ : Equiv.Perm (Fin m)) :
    (groupedPairMatrix Z (σ • t)).det = (groupedPairMatrix Z t).det := by sorry
