-- Prove2me | Theorems.hex_93.hex_05.Thm_ColomboGeneralK2_Odd_recursivePf_debruijn_full_domain
-- name    : ColomboGeneralK2.Odd.recursivePf_debruijn_full_domain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:29.24757+00:00
-- url     : https://prove2.me/theorems/9305d56e-e859-5e68-9ca9-cf7016587368
-- title:
--   Odd: recursive Pf debruijn full domain
-- statement:
--   Arbitrary-size measure-theoretic de Bruijn identity on the labelled full
--   domain, with the coefficient in the paper-facing `1 / m!` direction.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L267-L285
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L267-L285

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem ColomboGeneralK2.Odd.recursivePf_debruijn_full_domain {m : Nat}
    [SigmaFinite mu]
    (Z : X → Fin (2 * m) → Fin 2 → Real)
    (hZ : PairIntegrable mu Z) :
    recursivePf m (fun i j ↦ ∫ x, pairWedge Z x i j ∂mu) =
      fullDomainCoefficient m *
        ∫ t : Fin m → X,
          (selectedPairMatrix Z (List.Vector.ofFn t)).det
          ∂(Measure.pi fun _ : Fin m ↦ mu) := by sorry
