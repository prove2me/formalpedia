-- Prove2me | Theorems.hex_b9.hex_3e.Thm_ColomboGeneralK2_Odd_selectedPairMatrix_det_ofFn_comp_perm_generic
-- name    : ColomboGeneralK2.Odd.selectedPairMatrix_det_ofFn_comp_perm_generic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:30.133135+00:00
-- url     : https://prove2.me/theorems/b93eb720-8679-5258-8e12-429a2bfd3ff1
-- title:
--   Odd: selected Pair Matrix det of Fn comp perm generic
-- statement:
--   Relabelling whole adjacent pairs over an arbitrary label type does not
--   change the selected determinant.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L240-L260
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L240-L260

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

theorem ColomboGeneralK2.Odd.selectedPairMatrix_det_ofFn_comp_perm_generic
    {m : Nat} {I R : Type*} [CommRing R]
    (Z : I → Fin (2 * m) → Fin 2 → R) (t : Fin m → I)
    (σ : Equiv.Perm (Fin m)) :
    (selectedPairMatrix Z (List.Vector.ofFn (t ∘ σ))).det =
      (selectedPairMatrix Z (List.Vector.ofFn t)).det := by sorry
