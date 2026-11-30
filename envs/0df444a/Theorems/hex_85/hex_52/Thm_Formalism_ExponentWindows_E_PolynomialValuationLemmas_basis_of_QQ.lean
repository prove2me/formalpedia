-- Prove2me | Theorems.hex_85.hex_52.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_basis_of_QQ
-- name    : Formalism.ExponentWindows.E.PolynomialValuationLemmas.basis_of_QQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:39:01.322272+00:00
-- url     : https://prove2.me/theorems/85524157-81ba-53ff-bbf5-bd6ab25016d7
-- title:
--   Polynomial Valuation Lemmas: basis of QQ
-- statement:
--   The Polynomial Valuation Lemmas construction uses the basis of QQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L169-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L169-L224

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PolynomialValuationLemmas
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.PolynomialValuationLemmas.basis_of_QQ [IsDomain O] [IsDiscreteValuationRing O] {l : O} (hl : ¬ IsUnit l)
    [IsAdicComplete (Ideal.span {l}) O] (φ : PowerSeries O →ₐ[O] PowerSeries O) {d : ℕ}
    (hd1 : 1 ≤ d) (hQ : Prim.QQ l (φ X) d) :
    (∀ a : PowerSeries O, ∃ a' : Fin d → PowerSeries O,
      a = ∑ t : Fin d, X ^ (t : ℕ) * φ (a' t)) ∧
    ∀ a' : Fin d → PowerSeries O, ∑ t : Fin d, X ^ (t : ℕ) * φ (a' t) = 0 → ∀ t, a' t = 0 := by sorry
