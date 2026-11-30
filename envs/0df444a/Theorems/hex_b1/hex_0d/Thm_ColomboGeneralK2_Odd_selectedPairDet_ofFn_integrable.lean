-- Prove2me | Theorems.hex_b1.hex_0d.Thm_ColomboGeneralK2_Odd_selectedPairDet_ofFn_integrable
-- name    : ColomboGeneralK2.Odd.selectedPairDet_ofFn_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:36.483964+00:00
-- url     : https://prove2.me/theorems/b10db320-47b6-49e0-9edd-991e3c72b818
-- title:
--   Odd: selected Pair Det of Fn integrable
-- statement:
--   The labelled determinant is integrable on the full finite product under
--   the frozen entrywise hypothesis.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L97-L133
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L97-L133

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem ColomboGeneralK2.Odd.selectedPairDet_ofFn_integrable [SigmaFinite mu] : ∀ {m : Nat}
    (Z : X → Fin (2 * m) → Fin 2 → Real), PairIntegrable mu Z →
      Integrable (fun t : Fin m → X ↦
        selectedPairDet Z (List.Vector.ofFn t))
        (Measure.pi fun _ : Fin m ↦ mu) := by sorry
