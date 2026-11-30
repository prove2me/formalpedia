-- Prove2me | Theorems.hex_87.hex_c1.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_sum_comp_le_factorial
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.sum_comp_le_factorial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:47:55.00415+00:00
-- url     : https://prove2.me/theorems/87c13a7a-ad08-46a3-acd9-80f41b4f104e
-- title:
--   Zeta Nonvanishing Criteria: sum comp le factorial
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the sum comp le factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L55-L64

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

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.sum_comp_le_factorial (ℓ : ℕ) [Fact ℓ.Prime] (A : Finset ℤ) (f : ℤ → ℤ)
    (hf : Set.InjOn f A) (n : ℕ) (hA : ∀ j ∈ A, 1 ≤ f j ∧ f j ≤ n) :
    ((∑ j ∈ A, padicValInt ℓ (f j) : ℕ) : ℝ) ≤ (n : ℝ) / ((ℓ : ℝ) - 1) := by sorry
