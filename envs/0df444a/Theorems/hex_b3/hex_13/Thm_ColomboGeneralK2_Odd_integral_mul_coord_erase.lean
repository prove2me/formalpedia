-- Prove2me | Theorems.hex_b3.hex_13.Thm_ColomboGeneralK2_Odd_integral_mul_coord_erase
-- name    : ColomboGeneralK2.Odd.integral_mul_coord_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:15.751348+00:00
-- url     : https://prove2.me/theorems/b313ead2-191e-557a-a425-65483bb5e45a
-- title:
--   Odd: integral mul coord erase
-- statement:
--   Fubini after separating one coordinate of a finite product.  This scalar
--   identity is valid with the Bochner integral's usual zero convention; the
--   integrability hypotheses are needed separately when distributing integrals
--   over finite sums.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L47-L61
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L47-L61

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem ColomboGeneralK2.Odd.integral_mul_coord_erase {n : Nat} (h : Fin (n + 1))
    [SigmaFinite mu]
    (f : X → Real) (g : (Fin n → X) → Real) :
    (∫ t : Fin (n + 1) → X,
        f (t h) * g (fun q ↦ t (h.succAbove q))
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ mu)) =
      (∫ x, f x ∂mu) *
        ∫ y : Fin n → X, g y ∂(Measure.pi fun _ : Fin n ↦ mu) := by sorry
