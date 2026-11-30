-- Prove2me | Theorems.hex_db.hex_1f.Thm_DiscreteGroups_sglob_LConv_Comm_nak_one
-- name    : DiscreteGroups.sglob.LConv.Comm.nak_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:16:18.90807+00:00
-- url     : https://prove2.me/theorems/db1f934c-476f-5fcf-8014-9baddd46f4f6
-- title:
--   Comm: nak one
-- statement:
--   The Comm construction uses the nak one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L193-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L193-L213

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem DiscreteGroups.sglob.LConv.Comm.nak_one (U : Submodule ℂ V) (c : Module.End ℂ V) (N : ℕ) (hc : c ^ N = 0)
    (hU : ∀ v ∈ U, c v ∈ U) (h : U ⊔ LinearMap.range c = ⊤) : U = ⊤ := by sorry
