-- Prove2me | Theorems.hex_54.hex_91.Thm_GroundTheory_Automorphic_Parabolic_map_comap_eq
-- name    : GroundTheory.Automorphic.Parabolic.map_comap_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:24:04.836059+00:00
-- url     : https://prove2.me/theorems/5491f10a-0713-5818-8d0f-f5363852619d
-- title:
--   Parabolic: map comap eq
-- statement:
--   The Parabolic construction uses the map comap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L46-L48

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

theorem GroundTheory.Automorphic.Parabolic.map_comap_eq (K : Subgroup H) :
    (K.comap e.toMulEquiv.toMonoidHom).map e.toMulEquiv.toMonoidHom = K := by sorry
