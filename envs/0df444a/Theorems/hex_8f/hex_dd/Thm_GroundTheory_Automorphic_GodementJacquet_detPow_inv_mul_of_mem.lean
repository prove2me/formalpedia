-- Prove2me | Theorems.hex_8f.hex_dd.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_inv_mul_of_mem
-- name    : GroundTheory.Automorphic.GodementJacquet.detPow_inv_mul_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:10:53.168721+00:00
-- url     : https://prove2.me/theorems/8fddaed9-1e5e-5a88-a449-dd3d47580807
-- title:
--   Godement Jacquet: det Pow inv mul of mem
-- statement:
--   The Godement Jacquet construction uses the det Pow inv mul of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInduced.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInduced.lean#L106-L108

import Mathlib
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
import Definitions.hex_6a.hex_3d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInduced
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
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
omit [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.detPow_inv_mul_of_mem {y : GL (Fin n) F} (hy : y ∈ integralGL F n) (g : GL (Fin n) F)
    (s : ℂ) : detPow (y⁻¹ * g) s = detPow g s := by sorry
