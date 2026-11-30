-- Prove2me | Theorems.hex_a6.hex_a9.Thm_GroundTheory_Automorphic_Parabolic_stabilizerOf_comp
-- name    : GroundTheory.Automorphic.Parabolic.stabilizerOf_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:23:35.932979+00:00
-- url     : https://prove2.me/theorems/a6a9d736-7e2d-5cd8-9866-5688cac83a33
-- title:
--   Parabolic: stabilizer Of comp
-- statement:
--   The Parabolic construction uses the stabilizer Of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L22-L24

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V)

theorem GroundTheory.Automorphic.Parabolic.stabilizerOf_comp (v : V) :
    (stabilizerOf (σ.comp e.toMulEquiv.toMonoidHom) v : Set G) = e ⁻¹' (stabilizerOf σ v : Set H) := by sorry
