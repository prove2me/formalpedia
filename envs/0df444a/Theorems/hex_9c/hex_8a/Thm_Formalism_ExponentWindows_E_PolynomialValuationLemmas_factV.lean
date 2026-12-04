-- Prove2me | Theorems.hex_9c.hex_8a.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_factV
-- name    : Formalism.ExponentWindows.E.PolynomialValuationLemmas.factV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:29:18.754886+00:00
-- url     : https://prove2.me/theorems/9c8abcbc-8029-510a-94ca-5f5a0b684525
-- title:
--   Polynomial Valuation Lemmas: fact V
-- statement:
--   The Polynomial Valuation Lemmas construction uses the fact V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L15-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L15-L43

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

theorem Formalism.ExponentWindows.E.PolynomialValuationLemmas.factV {O : Type} [CommRing O] [IsLocalRing O] {ℓ : ℕ} {u x : Oˣ} (hp : ℓ.Prime)
    (h3 : 3 ≤ ℓ) (hl : ¬ IsUnit (ℓ : O)) (hu : (u : O) = 1 + (ℓ : O) * (x : O)) :
    FactVval u ℓ := by sorry
