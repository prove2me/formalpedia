-- Prove2me | Theorems.hex_4e.hex_7d.Thm_GroundTheory_Automorphic_GL2ProductCompleteness_coe_repD_apply
-- name    : GroundTheory.Automorphic.GL2ProductCompleteness.coe_repD_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:32:28.467126+00:00
-- url     : https://prove2.me/theorems/4e7d1452-a30b-5f4e-b3f8-8634bc62e4ee
-- title:
--   GL2 Product Completeness: coe rep D apply
-- statement:
--   The GL2 Product Completeness construction uses the coe rep D apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/GL2ProductCompleteness/EqSmulOfMemWindowOrbitClosure.lean#L330-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/GL2ProductCompleteness/EqSmulOfMemWindowOrbitClosure.lean#L330-L331

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_c0.hex_1f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2ProductCompleteness_EqSmulOfMemWindowOrbitClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate ComplexStarModule
open Set Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2ProductCompleteness
set_option linter.unusedSectionVars false
variable {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G] [Group G₁] [TopologicalSpace G₁]
  [Group G₂] [TopologicalSpace G₂]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (τ : UnitaryRep G V) (ι₁ : G₁ →* G) (ι₂ : G₂ →* G)
variable (D : Submodule ℂ V) [CompleteSpace D]
variable {τ ι₁ ι₂ D}
variable {v : V}

theorem GroundTheory.Automorphic.GL2ProductCompleteness.coe_repD_apply (hs : Splitting τ ι₁ ι₂ D) (hι₂ : Continuous ι₂) (b : G₂) (x : D) :
    ((repD hs hι₂ b x : D) : V) = τ (ι₂ b) x := by sorry

attribute [defeq] GroundTheory.Automorphic.GL2ProductCompleteness.coe_repD_apply
