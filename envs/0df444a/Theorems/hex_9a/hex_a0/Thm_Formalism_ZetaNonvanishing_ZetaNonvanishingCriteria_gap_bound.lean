-- Prove2me | Theorems.hex_9a.hex_a0.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_gap_bound
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.gap_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:29:52.095227+00:00
-- url     : https://prove2.me/theorems/9aa0b6e6-9e54-473f-9069-1adc59edab17
-- title:
--   Zeta Nonvanishing Criteria: gap bound
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the gap bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L83-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L83-L151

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

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.gap_bound (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (a S η b : ℕ) (R₁ R₂ : Finset ℤ)
    (hab : 2 * a + η ≤ b)
    (h1 : R₁ ⊆ Finset.Icc ((b : ℤ) - a + 1) b)
    (h2 : R₂ ⊆ Finset.Icc ((b : ℤ) + 1) ((b : ℤ) + S + a) ∪ Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a))
    (j₀ : ℤ) (hj₀ : j₀ ∈ R₁) :
    (((∑ j ∈ R₂, padicValInt ℓ (j₀ - j)) + ∑ j ∈ R₁.erase j₀, padicValInt ℓ (j₀ - j) : ℕ) : ℝ) ≤
      ((3 * a + S + 2 * η : ℕ) : ℝ) / ((ℓ : ℝ) - 1) + Real.logb ℓ ((b + η : ℕ) : ℝ) := by sorry
