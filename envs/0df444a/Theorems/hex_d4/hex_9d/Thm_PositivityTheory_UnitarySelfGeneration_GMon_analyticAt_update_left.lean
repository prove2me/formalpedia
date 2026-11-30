-- Prove2me | Theorems.hex_d4.hex_9d.Thm_PositivityTheory_UnitarySelfGeneration_GMon_analyticAt_update_left
-- name    : PositivityTheory.UnitarySelfGeneration.GMon.analyticAt_update_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:21:52.801526+00:00
-- url     : https://prove2.me/theorems/d49d51dc-14cd-48f3-a25c-361601c0a45b
-- title:
--   GMon: analytic At update left
-- statement:
--   The GMon construction uses the analytic At update left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GMonomial.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GMonomial.lean#L21-L27

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open Metric Filter Topology Set
open PositivityTheory.UnitarySelfGeneration.GMon
variable {e : ℕ}

theorem PositivityTheory.UnitarySelfGeneration.GMon.analyticAt_update_left (i : Fin e) (t : ℂ) (z : Fin e → ℂ) :
    AnalyticAt ℂ (fun w : Fin e → ℂ => Function.update w i t) z := by sorry
