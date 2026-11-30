-- Prove2me | Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_Odd_orderedChamber_isFundamentalDomain
-- name    : ColomboGeneralK2.Odd.orderedChamber_isFundamentalDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:59.018473+00:00
-- url     : https://prove2.me/theorems/66e3b57b-5227-41f4-9002-6574c1ff0124
-- title:
--   Odd: ordered Chamber is Fundamental Domain
-- statement:
--   The strict ordered chamber is an unconditional fundamental domain for
--   coordinate permutations under finite real product measure.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L205-L209
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L205-L209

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

theorem ColomboGeneralK2.Odd.orderedChamber_isFundamentalDomain (m : Nat) :
    IsFundamentalDomain (Equiv.Perm (Fin m)) (orderedChamber m)
      (tupleVolume m) := by sorry
