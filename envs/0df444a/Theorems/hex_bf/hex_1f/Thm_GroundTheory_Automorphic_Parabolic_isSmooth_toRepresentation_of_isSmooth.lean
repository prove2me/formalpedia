-- Prove2me | Theorems.hex_bf.hex_1f.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_toRepresentation_of_isSmooth
-- name    : GroundTheory.Automorphic.Parabolic.isSmooth_toRepresentation_of_isSmooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:02.772629+00:00
-- url     : https://prove2.me/theorems/bf1f4f64-dbc0-5639-98d3-59ab2a86d3a5
-- title:
--   Parabolic: is Smooth to Representation of is Smooth
-- statement:
--   The Parabolic construction uses the is Smooth to Representation of is Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L231-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L231-L237

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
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
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.Parabolic.isSmooth_toRepresentation_of_isSmooth {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hρ : IsSmooth ρ) (Y : Subrepresentation ρ) : IsSmooth Y.toRepresentation := by sorry
