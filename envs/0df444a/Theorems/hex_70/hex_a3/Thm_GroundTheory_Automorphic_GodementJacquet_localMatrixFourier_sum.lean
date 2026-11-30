-- Prove2me | Theorems.hex_70.hex_a3.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_sum
-- name    : GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:49:57.454229+00:00
-- url     : https://prove2.me/theorems/70a3a12c-e06c-5540-b6a2-addede9fcd4d
-- title:
--   Godement Jacquet: local Matrix Fourier sum
-- statement:
--   The Godement Jacquet construction uses the local Matrix Fourier sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedLevi.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedLevi.lean#L54-L70

import Mathlib
import Definitions.hex_26.hex_ec.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedParabolic
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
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
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}

theorem GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_sum (ψ : AddChar F Circle) (hψ : Continuous ψ) {ι : Type*}
    (S : Finset ι) (c : ι → ℂ) {T : ι → Matrix (Fin n) (Fin n) F → ℂ}
    (hT : ∀ p ∈ S, IsSchwartzBruhat (T p)) (Z : Matrix (Fin n) (Fin n) F) :
    localMatrixFourier ψ (fun X => ∑ p ∈ S, c p * T p X) Z =
      ∑ p ∈ S, c p * localMatrixFourier ψ (T p) Z := by sorry
