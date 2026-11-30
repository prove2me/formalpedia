-- Prove2me | Theorems.hex_9a.hex_db.Thm_P2M_GroundTheory_Automorphic_GJGlobal_Modulus_isAddHaarMeasure_map_vecMul__512273eebf24
-- name    : P2M_GroundTheory_Automorphic_GJGlobal_Modulus_isAddHaarMeasure_map_vecMul__512273eebf24
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:38.001721+00:00
-- url     : https://prove2.me/theorems/9adbc67d-cd4e-5fb5-8940-37e9004c0085
-- title:
--   P2 M Ground Theory Automorphic GJGlobal Modulus is Add Haar Measure map vec Mul  512273eebf24: P2 M Ground Theory Automorphic GJGlobal Modulus is Add Haar Measure map vec Mul  512273eebf24
-- statement:
--   The P2 M Ground Theory Automorphic GJGlobal Modulus is Add Haar Measure map vec Mul  512273eebf24 construction uses the P2 M Ground Theory Automorphic GJGlobal Modulus is Add Haar Measure map vec Mul  512273eebf24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L92-L95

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

theorem P2M_GroundTheory_Automorphic_GJGlobal_Modulus_isAddHaarMeasure_map_vecMul__512273eebf24 (g : GL (Fin n) 𝔸[K]) :
    ((adeleMeasurePi K (ι := Fin n)).map fun x => x ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K])).IsAddHaarMeasure := by sorry

alias «GroundTheory».«Automorphic».«GJGlobal».«Modulus».«isAddHaarMeasure_map_vecMul'» := P2M_GroundTheory_Automorphic_GJGlobal_Modulus_isAddHaarMeasure_map_vecMul__512273eebf24
