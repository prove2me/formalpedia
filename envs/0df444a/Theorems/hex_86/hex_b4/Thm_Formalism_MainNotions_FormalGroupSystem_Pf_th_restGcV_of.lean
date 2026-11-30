-- Prove2me | Theorems.hex_86.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_restGcV_of
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_restGcV_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:55.363524+00:00
-- url     : https://prove2.me/theorems/86b45587-17f4-54d8-9afe-8966d57f2125
-- title:
--   Pf: th rest Gc V of
-- statement:
--   The Pf construction uses the th rest Gc V of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThRestGcVOf.lean#L27-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThRestGcVOf.lean#L27-L57

import Definitions.hex_30.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TwoSumsCondition
import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Definitions.hex_89.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThRestGcVOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser)
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_restGcV_of (hG : RestGc p) : ea_RestGcV X := by sorry
