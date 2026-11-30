-- Prove2me | Theorems.hex_9f.hex_90.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_assoc_pow_valuation
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.assoc_pow_valuation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:41:47.826318+00:00
-- url     : https://prove2.me/theorems/9f903cbd-319b-55f3-8acd-c2cee7221d3a
-- title:
--   Zeta Nonvanishing Criteria: assoc pow valuation
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the assoc pow valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L163-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L163-L169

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

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.assoc_pow_valuation {ℓ : ℕ} [Fact ℓ.Prime] {y : ℤ_[ℓ]} (hy : y ≠ 0) :
    Associated y ((ℓ : ℤ_[ℓ]) ^ y.valuation) := by sorry
