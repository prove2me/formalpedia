-- Prove2me | Theorems.hex_64.hex_37.Thm_GroundTheory_Global_tendsto_continuedDedekindZeta_div_pow_zero
-- name    : GroundTheory.Global.tendsto_continuedDedekindZeta_div_pow_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:54.73919+00:00
-- url     : https://prove2.me/theorems/643771be-048a-5858-a51e-29c39a37b229
-- title:
--   Global: tendsto continued Dedekind Zeta div pow zero
-- statement:
--   The Global construction uses the tendsto continued Dedekind Zeta div pow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/ClassNumberFormula.lean#L40-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/ClassNumberFormula.lean#L40-L73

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

theorem GroundTheory.Global.tendsto_continuedDedekindZeta_div_pow_zero :
    Tendsto (fun s ↦ continuedDedekindZeta K s / s ^ (nrRealPlaces K + nrComplexPlaces K - 1))
      (𝓝[≠] 0) (𝓝 (-((classNumber K * regulator K / torsionOrder K : ℝ) : ℂ))) := by sorry
