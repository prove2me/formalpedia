-- Prove2me | Theorems.hex_62.hex_8a.Thm_GroundTheory_Automorphic_GodementJacquet_isSchwartzBruhat_indGL
-- name    : GroundTheory.Automorphic.GodementJacquet.isSchwartzBruhat_indGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:25:48.37649+00:00
-- url     : https://prove2.me/theorems/628af0ce-e66a-5265-8e54-4b0b6f61975d
-- title:
--   Godement Jacquet: is Schwartz Bruhat ind GL
-- statement:
--   The Godement Jacquet construction uses the is Schwartz Bruhat ind GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L28-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L28-L59

import Mathlib
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}

theorem GroundTheory.Automorphic.GodementJacquet.isSchwartzBruhat_indGL {S : Set (GL (Fin m) F)} (hSc : IsCompact S) (hSo : IsOpen S) :
    IsSchwartzBruhat (indGL S) := by sorry
