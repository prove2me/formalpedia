-- Prove2me | Theorems.hex_b6.hex_60.Thm_ColomboGeneralK2_Odd_selectedPairDet_ofFn_owner_laplace
-- name    : ColomboGeneralK2.Odd.selectedPairDet_ofFn_owner_laplace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:12.161053+00:00
-- url     : https://prove2.me/theorems/b66010d4-8df8-5118-a6c5-926db16f3513
-- title:
--   Odd: selected Pair Det of Fn owner laplace
-- statement:
--   Owner-pair Laplace expansion specialized to a labelled function tuple.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L84-L93
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L84-L93

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem ColomboGeneralK2.Odd.selectedPairDet_ofFn_owner_laplace {n : Nat}
    {I : Type*} (Z : I → Fin (2 * (n + 1)) → Fin 2 → Real)
    (t : Fin (n + 1) → I) :
    selectedPairDet Z (List.Vector.ofFn t) =
      ∑ h : Fin (n + 1), ∑ k : Fin (2 * n + 1),
        (-1 : Real) ^ (k : Nat) * pairWedge Z (t h) 0 (Fin.succ k) *
          selectedPairDet (eraseFirstPartnerRows Z k)
            (List.Vector.ofFn fun q ↦ t (h.succAbove q)) := by sorry
