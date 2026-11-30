-- Prove2me | Theorems.hex_c9.hex_41.Thm_GroundTheory_Automorphic_RightCosetSpace_mem_centralizerIn
-- name    : GroundTheory.Automorphic.RightCosetSpace.mem_centralizerIn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:24:32.06449+00:00
-- url     : https://prove2.me/theorems/c94176ae-1f2e-501f-ae80-cf68b4ecff47
-- title:
--   Right Coset Space: mem centralizer In
-- statement:
--   The Right Coset Space construction uses the mem centralizer In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L39-L41

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G]

theorem GroundTheory.Automorphic.RightCosetSpace.mem_centralizerIn {Γ : Subgroup G} {γ δ : G} :
    δ ∈ centralizerIn Γ γ ↔ δ ∈ Γ ∧ δ⁻¹ * γ * δ = γ := by sorry
