-- Prove2me | Theorems.hex_6c.hex_88.Thm_ColomboGeneralK2_Odd_integral_selectedPairDet_ofFn_succ
-- name    : ColomboGeneralK2.Odd.integral_selectedPairDet_ofFn_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:56.207236+00:00
-- url     : https://prove2.me/theorems/6c88406c-a829-4e3c-83fd-bef7aea52604
-- title:
--   Odd: integral selected Pair Det of Fn succ
-- statement:
--   Integrating the owner-pair Laplace expansion separates the chosen wedge
--   from the determinant in the remaining coordinates.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L137-L220
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L137-L220

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem ColomboGeneralK2.Odd.integral_selectedPairDet_ofFn_succ {n : Nat}
    [SigmaFinite mu]
    (Z : X → Fin (2 * (n + 1)) → Fin 2 → Real)
    (hZ : PairIntegrable mu Z) :
    (∫ t : Fin (n + 1) → X,
        selectedPairDet Z (List.Vector.ofFn t)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ mu)) =
      ∑ _h : Fin (n + 1), ∑ k : Fin (2 * n + 1),
        (-1 : Real) ^ (k : Nat) *
          (∫ x, pairWedge Z x 0 (Fin.succ k) ∂mu) *
          ∫ y : Fin n → X,
            selectedPairDet (eraseFirstPartnerRows Z k) (List.Vector.ofFn y)
            ∂(Measure.pi fun _ : Fin n ↦ mu) := by sorry
