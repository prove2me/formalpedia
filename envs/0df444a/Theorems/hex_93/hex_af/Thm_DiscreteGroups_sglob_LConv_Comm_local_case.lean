-- Prove2me | Theorems.hex_93.hex_af.Thm_DiscreteGroups_sglob_LConv_Comm_local_case
-- name    : DiscreteGroups.sglob.LConv.Comm.local_case
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:20:38.432392+00:00
-- url     : https://prove2.me/theorems/93af3f17-f952-58d0-a3c0-b9c9e70a6edc
-- title:
--   Comm: local case
-- statement:
--   The Comm construction uses the local case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L433-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L433-L514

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

theorem DiscreteGroups.sglob.LConv.Comm.local_case (l t c : ℕ) (hP : Pl l (t * t) c) (n : ℕ) (IH : IHn l t c n) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (hn : finrank ℂ V = n)
    (a : Fin (l + 1) → Module.End ℂ V) (ha : ∀ i j, a i * a j = a j * a i) (μ : Fin (l + 1) → ℂ)
    (N : Fin (l + 1) → ℕ)
    (hs : ¬∃ i, LinearMap.range ((a i - algebraMap ℂ (Module.End ℂ V) (μ i)) ^ N i) ≠ ⊥) :
    t * finrank ℂ (Algebra.adjoin ℂ (Set.range a)) ≤ n ^ 2 + c * n := by sorry
