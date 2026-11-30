-- Prove2me | Theorems.hex_cb.hex_7a.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_hom
-- name    : DiscreteGroups.sglob.LConv.Comm.finrank_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:33.631534+00:00
-- url     : https://prove2.me/theorems/cb7a6371-8972-5144-a66a-f13df6e111f3
-- title:
--   Comm: finrank hom
-- statement:
--   The Comm construction uses the finrank hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L174-L179

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.Comm
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem DiscreteGroups.sglob.LConv.Comm.finrank_hom [FiniteDimensional ℂ V] (W : Submodule ℂ V) :
    finrank ℂ (W →ₗ[ℂ] V) = finrank ℂ W * finrank ℂ V := by sorry
