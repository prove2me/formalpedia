-- Prove2me | Theorems.hex_99.hex_24.Thm_PositivityTheory_UnitarySelfGeneration_GMon_isBigO_coord
-- name    : PositivityTheory.UnitarySelfGeneration.GMon.isBigO_coord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:23:02.744319+00:00
-- url     : https://prove2.me/theorems/99240047-0a7e-45d5-8650-4ad3ec9c62a7
-- title:
--   GMon: is Big O coord
-- statement:
--   The GMon construction uses the is Big O coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GMonomial.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GMonomial.lean#L44-L55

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

theorem PositivityTheory.UnitarySelfGeneration.GMon.isBigO_coord {G : (Fin e → ℂ) → ℂ} {b : Fin e → ℂ} (i : Fin e) (hG : AnalyticAt ℂ G b) (hb : b i = 0)
    (h0 : ∀ᶠ z in 𝓝 b, z i = 0 → G z = 0) : ∃ C : ℝ, ∀ᶠ z in 𝓝 b, ‖G z‖ ≤ C * ‖z i‖ := by sorry
