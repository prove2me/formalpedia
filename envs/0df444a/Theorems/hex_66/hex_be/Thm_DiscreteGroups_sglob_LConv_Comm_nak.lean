-- Prove2me | Theorems.hex_66.hex_be.Thm_DiscreteGroups_sglob_LConv_Comm_nak
-- name    : DiscreteGroups.sglob.LConv.Comm.nak
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:16:32.662956+00:00
-- url     : https://prove2.me/theorems/66be4eba-31a2-5e94-8ac0-39362d4fb529
-- title:
--   Comm: nak
-- statement:
--   The Comm construction uses the nak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L230-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L230-L252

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

theorem DiscreteGroups.sglob.LConv.Comm.nak {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → Module.End ℂ V)
    (hcomm : ∀ i j, b i * b j = b j * b i) (hnil : ∀ i, ∃ N : ℕ, b i ^ N = 0) :
    ∀ U : Submodule ℂ V, (∀ i, ∀ v ∈ U, b i v ∈ U) →
      U ⊔ (⨆ i ∈ s, LinearMap.range (b i)) = ⊤ → U = ⊤ := by sorry
