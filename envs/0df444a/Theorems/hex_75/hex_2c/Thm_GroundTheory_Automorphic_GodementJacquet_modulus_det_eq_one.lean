-- Prove2me | Theorems.hex_75.hex_2c.Thm_GroundTheory_Automorphic_GodementJacquet_modulus_det_eq_one
-- name    : GroundTheory.Automorphic.GodementJacquet.modulus_det_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:25:40.69076+00:00
-- url     : https://prove2.me/theorems/752c2d42-76c8-5bed-a66a-e714b6facf2d
-- title:
--   Godement Jacquet: modulus det eq one
-- statement:
--   The Godement Jacquet construction uses the modulus det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L125-L130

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

theorem GroundTheory.Automorphic.GodementJacquet.modulus_det_eq_one {k : GL (Fin m) F} (hk : k ∈ integralGL F m) :
    LocalField.modulus (k : Matrix (Fin m) (Fin m) F).det = 1 := by sorry
