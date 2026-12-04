-- Prove2me | Theorems.hex_a4.hex_87.Thm_P2M_GroundTheory_Automorphic_GJGlobal_Modulus_map_vecMul_adelicBorel__e370ad03c76c
-- name    : P2M_GroundTheory_Automorphic_GJGlobal_Modulus_map_vecMul_adelicBorel__e370ad03c76c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:40.35718+00:00
-- url     : https://prove2.me/theorems/a487d7e6-603e-558f-ae47-bcb76dc50ead
-- title:
--   P2 M Ground Theory Automorphic GJGlobal Modulus map vec Mul adelic Borel  e370ad03c76c: P2 M Ground Theory Automorphic GJGlobal Modulus map vec Mul adelic Borel  e370ad03c76c
-- statement:
--   The P2 M Ground Theory Automorphic GJGlobal Modulus map vec Mul adelic Borel  e370ad03c76c construction uses the P2 M Ground Theory Automorphic GJGlobal Modulus map vec Mul adelic Borel  e370ad03c76c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L288-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L288-L336

import Mathlib
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal GroundTheory.Automorphic.GJGlobal.Modulus
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem P2M_GroundTheory_Automorphic_GJGlobal_Modulus_map_vecMul_adelicBorel__e370ad03c76c {b : GL (Fin n) 𝔸[K]}
    (hb : b ∈ (adelicBorel : Subgroup (AdelicGLn.AdelicGL K n))) :
    (adeleMeasurePi K).map (fun x => x ᵥ* (b : Matrix (Fin n) (Fin n) 𝔸[K])) =
      ENNReal.ofReal ((IdeleGroup.ideleModule K (Matrix.GeneralLinearGroup.det b) : ℝ))⁻¹ •
        adeleMeasurePi K (ι := Fin n) := by sorry

alias «GroundTheory».«Automorphic».«GJGlobal».«Modulus».«map_vecMul_adelicBorel'» := P2M_GroundTheory_Automorphic_GJGlobal_Modulus_map_vecMul_adelicBorel__e370ad03c76c
