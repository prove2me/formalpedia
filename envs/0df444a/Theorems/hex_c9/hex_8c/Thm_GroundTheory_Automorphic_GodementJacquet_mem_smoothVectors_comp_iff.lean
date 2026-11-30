-- Prove2me | Theorems.hex_c9.hex_8c.Thm_GroundTheory_Automorphic_GodementJacquet_mem_smoothVectors_comp_iff
-- name    : GroundTheory.Automorphic.GodementJacquet.mem_smoothVectors_comp_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:42:07.79315+00:00
-- url     : https://prove2.me/theorems/c98c5b54-c2fe-51bc-866f-285e5e52894f
-- title:
--   Godement Jacquet: mem smooth Vectors comp iff
-- statement:
--   The Godement Jacquet construction uses the mem smooth Vectors comp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L92-L98

import Mathlib
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [Group G₂]
  [TopologicalSpace G₂] [IsTopologicalGroup G₂] (e : G₁ ≃ₜ* G₂) {W : Type*} [AddCommGroup W]
  [Module ℂ W] (ρ : Representation ℂ G₂ W)

theorem GroundTheory.Automorphic.GodementJacquet.mem_smoothVectors_comp_iff {v : W} :
    v ∈ smoothVectors (ρ.comp e.toMonoidHom) ↔ v ∈ smoothVectors ρ := by sorry
