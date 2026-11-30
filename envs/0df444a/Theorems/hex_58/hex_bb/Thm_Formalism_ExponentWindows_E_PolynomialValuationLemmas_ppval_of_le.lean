-- Prove2me | Theorems.hex_58.hex_bb.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_ppval_of_le
-- name    : Formalism.ExponentWindows.E.PolynomialValuationLemmas.ppval_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:29:12.338415+00:00
-- url     : https://prove2.me/theorems/58bb846e-3a0e-5a50-81e5-77bf03e06239
-- title:
--   Polynomial Valuation Lemmas: ppval of le
-- statement:
--   The Polynomial Valuation Lemmas construction uses the ppval of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L73-L78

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

theorem Formalism.ExponentWindows.E.PolynomialValuationLemmas.ppval_of_le {O : Type} [CommRing O] (u : Oˣ) (ℓ E kap : ℕ) (JS JS' : Finset ℤ)
    (hp : ℓ.Prime) (hV : FactVval u ℓ) (hk : kapExp ℓ E JS + kapExp ℓ E JS' ≤ 2 * kap) :
    PPval ℓ kap (G.PPoly u ℓ E JS) (G.PPoly u ℓ E JS') := by sorry
