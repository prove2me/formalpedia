-- Prove2me | Theorems.hex_7a.hex_a4.Thm_GlobalTheory_FrechetOpenMapping_closure_image_mem_nhds
-- name    : GlobalTheory.FrechetOpenMapping.closure_image_mem_nhds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:48:10.066875+00:00
-- url     : https://prove2.me/theorems/7aa4d23b-1e6a-5b77-9dba-10cdd015d18e
-- title:
--   Frechet Open Mapping: closure image mem nhds
-- statement:
--   The Frechet Open Mapping construction uses the closure image mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBijectionRightInverse.lean#L17-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBijectionRightInverse.lean#L17-L53

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped SchwartzMap Pointwise
open GlobalTheory
open GlobalTheory.FrechetOpenMapping
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]

theorem GlobalTheory.FrechetOpenMapping.closure_image_mem_nhds [BaireSpace F] (T : E →L[ℂ] F) (hT : Function.Surjective T)
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) : closure (T '' U) ∈ 𝓝 (0 : F) := by sorry
