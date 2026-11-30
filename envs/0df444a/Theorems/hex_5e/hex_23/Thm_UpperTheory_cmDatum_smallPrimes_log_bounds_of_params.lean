-- Prove2me | Theorems.hex_5e.hex_23.Thm_UpperTheory_cmDatum_smallPrimes_log_bounds_of_params
-- name    : UpperTheory.cmDatum_smallPrimes_log_bounds_of_params
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:33:51.868904+00:00
-- url     : https://prove2.me/theorems/5e234eed-158f-49ee-8b81-223be0ef3385
-- title:
--   Upper Theory: cm Datum small Primes log bounds of params
-- statement:
--   The Upper Theory construction uses the cm Datum small Primes log bounds of params property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CMTraceForms/CmDatumSmallPrimesLogBoundsOfParams.lean#L9-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CMTraceForms/CmDatumSmallPrimesLogBoundsOfParams.lean#L9-L54

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_c4.hex_43.Def_Development_AutomorphicArithmetic_CMTraceForms_SumLogPrimeFactorsMulTwoAddLogbLe
import Definitions.hex_97.hex_71.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSmallPrimesLogBoundsOfParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.HC

theorem UpperTheory.cmDatum_smallPrimes_log_bounds_of_params :
    ∀ (D : D7) (L : SizeData₂ D), ParameterChoice' D L →
      (∑ p ∈ D.host.small, Real.log (p : ℝ)) * (2 + Real.logb 2 D.host.QS) ≤ 11 * L.sc.L ∧ Real.log D.host.QS ≤ L.sc.x ^ (L.sc.eps / 4) := by sorry
