-- Prove2me | Theorems.hex_9a.hex_52.Thm_ColomboGeneralK2_Odd_pairedOrderedChamber_isFundamentalDomain
-- name    : ColomboGeneralK2.Odd.pairedOrderedChamber_isFundamentalDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:15.98393+00:00
-- url     : https://prove2.me/theorems/9a5254de-3de1-5d50-990d-9b3a5976da8a
-- title:
--   Odd: paired Ordered Chamber is Fundamental Domain
-- statement:
--   `a₀<⋯<aₘ₋₁` and `b₀<⋯<bₘ₋₁` form one fundamental domain
--   for the two independent label permutations.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L624-L666
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L624-L666

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.pairedOrderedChamber_isFundamentalDomain (m : Nat) :
    IsFundamentalDomain
      (Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
      (orderedChamber m ×ˢ orderedChamber m)
      ((tupleVolume m).prod (tupleVolume m)) := by sorry
