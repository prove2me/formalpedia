-- Prove2me | Theorems.hex_70.hex_87.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_comp_mul_left
-- name    : GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_comp_mul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:11.168927+00:00
-- url     : https://prove2.me/theorems/7087471d-bd3b-5260-bd07-5f7885282241
-- title:
--   Godement Jacquet: local Matrix Fourier comp mul left
-- statement:
--   The Godement Jacquet construction uses the local Matrix Fourier comp mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L62-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L62-L78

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

theorem GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_comp_mul_left {ψ : AddChar F Circle} (Φ : Matrix (Fin m) (Fin m) F → ℂ)
    (y : GL (Fin m) F) (W : Matrix (Fin m) (Fin m) F) :
    localMatrixFourier ψ (fun Z => Φ ((y : Matrix (Fin m) (Fin m) F) * Z)) W =
      ((LocalField.modulus (y : Matrix (Fin m) (Fin m) F).det : ℝ) ^ m)⁻¹ •
        localMatrixFourier ψ Φ (W * ((y⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)) := by sorry
