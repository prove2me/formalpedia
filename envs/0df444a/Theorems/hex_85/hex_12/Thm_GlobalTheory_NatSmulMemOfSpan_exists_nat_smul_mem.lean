-- Prove2me | Theorems.hex_85.hex_12.Thm_GlobalTheory_NatSmulMemOfSpan_exists_nat_smul_mem
-- name    : GlobalTheory.NatSmulMemOfSpan.exists_nat_smul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:18:32.508172+00:00
-- url     : https://prove2.me/theorems/85129492-4333-54fd-bc45-395ff96ec620
-- title:
--   Nat Smul Mem Of Span: exists nat smul mem
-- statement:
--   The Nat Smul Mem Of Span construction uses the exists nat smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNatSmulMemOfMemSpan.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNatSmulMemOfMemSpan.lean#L55-L59

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_2b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNatSmulMemOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.NatSmulMemOfSpan

theorem GlobalTheory.NatSmulMemOfSpan.exists_nat_smul_mem {D : Formalism.BasicNotions.D7} (Λ : GlobalTheory.Unfold.LV D)
    (hΛ : Submodule.IsLattice ((Formalism.BasicNotions.D7.host D).E) Λ)
    (v : Formalism.BasicNotions.HSpace.V (Formalism.MainNotions.S.VS D)) :
    ∃ n : ℕ, 0 < n ∧ (n : (Formalism.BasicNotions.D7.host D).E) • v ∈ Λ := by sorry
