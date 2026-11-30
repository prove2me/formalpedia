-- Prove2me | Theorems.hex_a2.hex_32.Thm_ColomboGeneralK2_Odd_paper_marsden_region
-- name    : ColomboGeneralK2.Odd.paper_marsden_region
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:42.130906+00:00
-- url     : https://prove2.me/theorems/a232554c-4eba-5079-bbec-1915831125e6
-- title:
--   Odd: paper marsden region
-- statement:
--   The interior evaluation region for the paper Marsden identity.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L739-L752
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L739-L752

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.paper_marsden_region {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) {y : ℝ}
    (hy : D.leftAnchor < y ∧ y < D.rightAnchor) :
    D.openKnot ⟨m - 2, by have hm' := D.hm; omega⟩ ≤ y ∧
      y < D.openKnot ⟨4 * m - 2 - (m - 2) - 1, by have hm' := D.hm; omega⟩ := by sorry
