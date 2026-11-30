-- Prove2me | Theorems.hex_64.hex_42.Thm_GroundTheory_Automorphic_GodementJacquet_indGL_mul_right
-- name    : GroundTheory.Automorphic.GodementJacquet.indGL_mul_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:50.155862+00:00
-- url     : https://prove2.me/theorems/6442770c-2170-5178-9b46-a595beab5af9
-- title:
--   Godement Jacquet: ind GL mul right
-- statement:
--   The Godement Jacquet construction uses the ind GL mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L143-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L143-L156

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
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.indGL_mul_right {K : Subgroup (GL (Fin m) F)} {k : GL (Fin m) F} (hk : k ∈ K)
    (X : Matrix (Fin m) (Fin m) F) :
    indGL (K : Set (GL (Fin m) F)) (X * (k : Matrix (Fin m) (Fin m) F)) =
      indGL (K : Set (GL (Fin m) F)) X := by sorry
