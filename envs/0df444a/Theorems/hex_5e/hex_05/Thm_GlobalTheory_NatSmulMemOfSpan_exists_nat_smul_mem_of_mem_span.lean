-- Prove2me | Theorems.hex_5e.hex_05.Thm_GlobalTheory_NatSmulMemOfSpan_exists_nat_smul_mem_of_mem_span
-- name    : GlobalTheory.NatSmulMemOfSpan.exists_nat_smul_mem_of_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:34:34.28492+00:00
-- url     : https://prove2.me/theorems/5e059e80-ed69-5f6e-b857-0b01a5d9869b
-- title:
--   Nat Smul Mem Of Span: exists nat smul mem of mem span
-- statement:
--   The Nat Smul Mem Of Span construction uses the exists nat smul mem of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNatSmulMemOfMemSpan.lean#L26-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNatSmulMemOfMemSpan.lean#L26-L53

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

theorem GlobalTheory.NatSmulMemOfSpan.exists_nat_smul_mem_of_mem_span {K V : Type*} [Field K] [NumberField K] [AddCommGroup V]
    [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (Λ : Submodule (𝓞 K) V) {v : V}
    (hv : v ∈ Submodule.span K (Λ : Set V)) : ∃ n : ℕ, 0 < n ∧ (n : K) • v ∈ Λ := by sorry
