-- Prove2me | Theorems.hex_6e.hex_26.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_sum_range_padicValNat_succ
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.sum_range_padicValNat_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:27:32.888578+00:00
-- url     : https://prove2.me/theorems/6e26d51e-887d-552a-91d5-7329f15ad074
-- title:
--   Zeta Nonvanishing Criteria: sum range padic Val Nat succ
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the sum range padic Val Nat succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L11-L17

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

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.sum_range_padicValNat_succ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ∑ k ∈ Finset.range n, padicValNat ℓ (k + 1) = padicValNat ℓ n.factorial := by sorry
