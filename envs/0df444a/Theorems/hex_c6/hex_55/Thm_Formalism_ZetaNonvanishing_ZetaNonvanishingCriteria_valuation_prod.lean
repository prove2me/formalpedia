-- Prove2me | Theorems.hex_c6.hex_55.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_valuation_prod
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.valuation_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:27:32.733784+00:00
-- url     : https://prove2.me/theorems/c6554b13-86de-53ce-a2a4-3ef226a3797a
-- title:
--   Zeta Nonvanishing Criteria: valuation prod
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the valuation prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L195-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L195-L205

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_bd.hex_af.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_PadicValNatFactorialLeReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
open Polynomial

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.valuation_prod {ℓ : ℕ} [Fact ℓ.Prime] (s : Finset ℤ) (f : ℤ → ℤ_[ℓ])
    (hf : ∀ j ∈ s, f j ≠ 0) :
    (∏ j ∈ s, f j) ≠ 0 ∧ PadicInt.valuation (∏ j ∈ s, f j) = ∑ j ∈ s, (f j).valuation := by sorry
