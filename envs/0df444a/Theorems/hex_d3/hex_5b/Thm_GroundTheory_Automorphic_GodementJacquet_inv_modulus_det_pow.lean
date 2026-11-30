-- Prove2me | Theorems.hex_d3.hex_5b.Thm_GroundTheory_Automorphic_GodementJacquet_inv_modulus_det_pow
-- name    : GroundTheory.Automorphic.GodementJacquet.inv_modulus_det_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:23.832052+00:00
-- url     : https://prove2.me/theorems/d35b846b-5756-5de8-b523-d0096bc9a724
-- title:
--   Godement Jacquet: inv modulus det pow
-- statement:
--   The Godement Jacquet construction uses the inv modulus det pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L185-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L185-L192

import Mathlib
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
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
open GLnLocal MeasureTheory Measure GJMatrix ValuativeRel
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {m : ℕ} [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]

theorem GroundTheory.Automorphic.GodementJacquet.inv_modulus_det_pow (y : GL (Fin m) F) :
    (((LocalField.modulus (y : Matrix (Fin m) (Fin m) F).det ^ m)⁻¹ : ℝ≥0) : ℝ) =
      ((LocalField.residueCard F : ℝ) ^ m) ^ ordDet y := by sorry
