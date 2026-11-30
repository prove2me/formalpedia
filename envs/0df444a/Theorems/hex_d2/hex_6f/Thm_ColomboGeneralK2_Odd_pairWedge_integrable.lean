-- Prove2me | Theorems.hex_d2.hex_6f.Thm_ColomboGeneralK2_Odd_pairWedge_integrable
-- name    : ColomboGeneralK2.Odd.pairWedge_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:59.765553+00:00
-- url     : https://prove2.me/theorems/d26fabc7-03f6-52f9-8426-72862f614369
-- title:
--   Odd: pair Wedge integrable
-- statement:
--   `PairIntegrable` also controls the reversed monomial in a wedge.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L24-L31
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L24-L31

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem ColomboGeneralK2.Odd.pairWedge_integrable {m : Nat}
    {Z : X → Fin (2 * m) → Fin 2 → Real}
    (hZ : PairIntegrable mu Z) (i j : Fin (2 * m)) :
    Integrable (fun t ↦ pairWedge Z t i j) mu := by sorry
