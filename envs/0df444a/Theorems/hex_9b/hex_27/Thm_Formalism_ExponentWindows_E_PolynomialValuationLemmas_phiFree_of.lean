-- Prove2me | Theorems.hex_9b.hex_27.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_phiFree_of
-- name    : Formalism.ExponentWindows.E.PolynomialValuationLemmas.phiFree_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:41:08.104263+00:00
-- url     : https://prove2.me/theorems/9b277233-dc52-4367-82c7-eaf678424baa
-- title:
--   Polynomial Valuation Lemmas: phi Free of
-- statement:
--   The Polynomial Valuation Lemmas construction uses the phi Free of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L246-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L246-L259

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
variable {B : Base O} {n : ℕ} {V₀ : Type} [AddCommGroup V₀] [Module (PowerSeries O) V₀]

theorem Formalism.ExponentWindows.E.PolynomialValuationLemmas.phiFree_of (L₀ : Lat B n V₀) (e₀ : V₀) (hU : IsUnitObj L₀ e₀) (i : ZMod n) (k : ℕ)
    (hB : B.PhiFree k) : L₀.PhiFree i k := by sorry
