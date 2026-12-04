-- Prove2me | Theorems.hex_90.hex_4a.Thm_PositivityTheory_CW_ExistsNormingFunctional_exists_norming
-- name    : PositivityTheory.CW.ExistsNormingFunctional.exists_norming
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:57:53.99243+00:00
-- url     : https://prove2.me/theorems/904a96d6-9249-5e8c-8e89-b5df8025fc03
-- title:
--   Exists Norming Functional: exists norming
-- statement:
--   The Exists Norming Functional construction uses the exists norming property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/SlopeLimitConstant.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/SlopeLimitConstant.lean#L9-L33

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_de.hex_ac.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SlopeLimitConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum Filter Topology
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.ExistsNormingFunctional

theorem PositivityTheory.CW.ExistsNormingFunctional.exists_norming {E : Type} [AddCommGroup E] [Module ℂ E] (q : Seminorm ℂ E) (x₀ : E) :
    ∃ φ : Module.Dual ℂ E, ‖φ x₀‖ = q x₀ ∧ ∀ x, ‖φ x‖ ≤ q x := by sorry
