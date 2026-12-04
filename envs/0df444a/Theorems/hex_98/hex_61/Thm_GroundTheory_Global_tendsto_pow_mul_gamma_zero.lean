-- Prove2me | Theorems.hex_98.hex_61.Thm_GroundTheory_Global_tendsto_pow_mul_gamma_zero
-- name    : GroundTheory.Global.tendsto_pow_mul_gamma_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:54.952607+00:00
-- url     : https://prove2.me/theorems/9861bffe-63ca-5cdd-94dc-c1ceb9d714c8
-- title:
--   Global: tendsto pow mul gamma zero
-- statement:
--   The Global construction uses the tendsto pow mul gamma zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/ClassNumberFormula.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/ClassNumberFormula.lean#L30-L38

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField InfinitePlace NumberField.Units Complex Topology Filter Set
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

theorem GroundTheory.Global.tendsto_pow_mul_gamma_zero :
    Tendsto (fun s : ℂ ↦ s ^ (nrRealPlaces K + nrComplexPlaces K) *
      (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K)) (𝓝[≠] 0)
      (𝓝 (2 ^ (nrRealPlaces K + nrComplexPlaces K))) := by sorry
