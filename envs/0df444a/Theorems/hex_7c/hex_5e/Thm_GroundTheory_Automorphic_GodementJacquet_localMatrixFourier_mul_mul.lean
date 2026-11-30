-- Prove2me | Theorems.hex_7c.hex_5e.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_mul_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_mul_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:11:48.286591+00:00
-- url     : https://prove2.me/theorems/7c5eada2-e6ff-56dd-bac5-af902c083e9d
-- title:
--   Godement Jacquet: local Matrix Fourier mul mul
-- statement:
--   The Godement Jacquet construction uses the local Matrix Fourier mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L83-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L83-L117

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

theorem GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_mul_mul (ψ : AddChar F Circle) {a b : GL (Fin n) F}
    (ha : a ∈ integralGL F n) (hb : b ∈ integralGL F n) (Φ : Matrix (Fin n) (Fin n) F → ℂ)
    (y : Matrix (Fin n) (Fin n) F) :
    localMatrixFourier ψ (fun X => Φ ((a : Matrix (Fin n) (Fin n) F) * X * (b : Matrix (Fin n) (Fin n) F))) y =
      localMatrixFourier ψ Φ (((b⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * y *
        ((a⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) := by sorry
