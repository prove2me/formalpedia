-- Prove2me | Theorems.hex_63.hex_54.Thm_GroundTheory_Automorphic_GodementJacquet_indGL_support
-- name    : GroundTheory.Automorphic.GodementJacquet.indGL_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:49.242231+00:00
-- url     : https://prove2.me/theorems/6354b091-9e69-5110-9007-bf1267578513
-- title:
--   Godement Jacquet: ind GL support
-- statement:
--   The Godement Jacquet construction uses the ind GL support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L61-L72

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

theorem GroundTheory.Automorphic.GodementJacquet.indGL_support {S : Set (GL (Fin m) F)} (hSc : IsCompact S) :
    ∃ K : Set (GL (Fin m) F), IsCompact K ∧
      ∀ X, indGL S X ≠ 0 → ∃ g ∈ K, (g : Matrix (Fin m) (Fin m) F) = X := by sorry
