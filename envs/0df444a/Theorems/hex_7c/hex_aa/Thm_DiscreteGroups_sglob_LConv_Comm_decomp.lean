-- Prove2me | Theorems.hex_7c.hex_aa.Thm_DiscreteGroups_sglob_LConv_Comm_decomp
-- name    : DiscreteGroups.sglob.LConv.Comm.decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:33.638112+00:00
-- url     : https://prove2.me/theorems/7caaf04e-9318-53da-90b2-fcc2c2faf359
-- title:
--   Comm: decomp
-- statement:
--   The Comm construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L371-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L371-L402

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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

theorem DiscreteGroups.sglob.LConv.Comm.decomp (l : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] (a : Fin (l + 1) → Module.End ℂ V)
    (b0 : Module.End ℂ V) (μ0 : ℂ) (hb0 : b0 = a 0 - algebraMap ℂ (Module.End ℂ V) μ0)
    (hxb : ∀ x ∈ Algebra.adjoin ℂ (Set.range a), x * b0 = b0 * x)
    (hb0mem : b0 ∈ Algebra.adjoin ℂ (Set.range a))
    (hle : Algebra.adjoin ℂ (Set.range fun j : Fin l => a j.succ) ≤ Algebra.adjoin ℂ (Set.range a))
    {x : Module.End ℂ V} (hx : x ∈ Algebra.adjoin ℂ (Set.range a)) :
    ∃ y ∈ Algebra.adjoin ℂ (Set.range fun j : Fin l => a j.succ),
      ∃ z ∈ Algebra.adjoin ℂ (Set.range a), x = y + b0 * z := by sorry
