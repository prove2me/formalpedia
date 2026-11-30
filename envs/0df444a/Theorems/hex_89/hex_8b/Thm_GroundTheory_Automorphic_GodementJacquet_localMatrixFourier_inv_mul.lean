-- Prove2me | Theorems.hex_89.hex_8b.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_inv_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_inv_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:11:58.261128+00:00
-- url     : https://prove2.me/theorems/898bce96-3b44-5e4e-9798-bb3b21ce4085
-- title:
--   Godement Jacquet: local Matrix Fourier inv mul
-- statement:
--   The Godement Jacquet construction uses the local Matrix Fourier inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L119-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L119-L125

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_inv_mul (ψ : AddChar F Circle) {x : GL (Fin n) F}
    (hx : x ∈ integralGL F n) (Φ : Matrix (Fin n) (Fin n) F → ℂ) (y : Matrix (Fin n) (Fin n) F) :
    localMatrixFourier ψ (fun X => Φ (((x⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * X)) y =
      localMatrixFourier ψ Φ (y * (x : Matrix (Fin n) (Fin n) F)) := by sorry
