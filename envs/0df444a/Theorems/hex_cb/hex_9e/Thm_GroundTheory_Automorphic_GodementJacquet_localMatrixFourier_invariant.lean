-- Prove2me | Theorems.hex_cb.hex_9e.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_invariant
-- name    : GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:12:01.523188+00:00
-- url     : https://prove2.me/theorems/cb9ebed4-3d10-5e16-9675-1b5e8c154374
-- title:
--   Godement Jacquet: local Matrix Fourier invariant
-- statement:
--   The Godement Jacquet construction uses the local Matrix Fourier invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L127-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L127-L151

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

theorem GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_invariant (ψ : AddChar F Circle) {K : Subgroup (GL (Fin n) F)}
    (hK0 : ∀ k ∈ K, k ∈ integralGL F n) {Φ : Matrix (Fin n) (Fin n) F → ℂ}
    (hΦK : ∀ k ∈ K, ∀ X, Φ ((k : Matrix (Fin n) (Fin n) F) * X) = Φ X ∧
      Φ (X * (k : Matrix (Fin n) (Fin n) F)) = Φ X) :
    ∀ k ∈ K, ∀ Y, localMatrixFourier ψ Φ ((k : Matrix (Fin n) (Fin n) F) * Y) =
      localMatrixFourier ψ Φ Y ∧
      localMatrixFourier ψ Φ (Y * (k : Matrix (Fin n) (Fin n) F)) = localMatrixFourier ψ Φ Y := by sorry
