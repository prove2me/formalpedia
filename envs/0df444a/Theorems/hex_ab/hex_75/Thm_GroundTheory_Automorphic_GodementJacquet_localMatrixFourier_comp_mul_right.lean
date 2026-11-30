-- Prove2me | Theorems.hex_ab.hex_75.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_comp_mul_right
-- name    : GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_comp_mul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:47.907193+00:00
-- url     : https://prove2.me/theorems/ab754f7e-f9be-5778-9a32-d1f153a0db5a
-- title:
--   Godement Jacquet: local Matrix Fourier comp mul right
-- statement:
--   The Godement Jacquet construction uses the local Matrix Fourier comp mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L107-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L107-L123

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

theorem GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_comp_mul_right {ψ : AddChar F Circle}
    (Φ : Matrix (Fin m) (Fin m) F → ℂ) (y : GL (Fin m) F) (W : Matrix (Fin m) (Fin m) F) :
    localMatrixFourier ψ (fun Z => Φ (Z * (y : Matrix (Fin m) (Fin m) F))) W =
      ((LocalField.modulus (y : Matrix (Fin m) (Fin m) F).det : ℝ) ^ m)⁻¹ •
        localMatrixFourier ψ Φ (((y⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) * W) := by sorry
