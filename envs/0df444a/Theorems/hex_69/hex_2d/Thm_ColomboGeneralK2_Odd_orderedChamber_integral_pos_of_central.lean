-- Prove2me | Theorems.hex_69.hex_2d.Thm_ColomboGeneralK2_Odd_orderedChamber_integral_pos_of_central
-- name    : ColomboGeneralK2.Odd.orderedChamber_integral_pos_of_central
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:36:01.453549+00:00
-- url     : https://prove2.me/theorems/692d9a54-c4ee-5e06-8171-aee15efaaf64
-- title:
--   Odd: ordered Chamber integral pos of central
-- statement:
--   A full-domain integrable function which is nonnegative on the ordered
--   chamber and strictly positive on the central simplex has strictly positive
--   ordered-chamber integral.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L147-L162
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L147-L162

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section

theorem ColomboGeneralK2.Odd.orderedChamber_integral_pos_of_central {m : Nat} (hm : 0 < m)
    {x : Fin (2 * m) → Real} (hx : StrictMono x)
    (f : (Fin m → Real) → Real)
    (hf : Integrable f (tupleVolume m))
    (hnonneg : ∀ t ∈ orderedChamber m, 0 ≤ f t)
    (hstrict : ∀ t ∈ centralSimplex x, 0 < f t) :
    0 < ∫ t in orderedChamber m, f t ∂tupleVolume m := by sorry
