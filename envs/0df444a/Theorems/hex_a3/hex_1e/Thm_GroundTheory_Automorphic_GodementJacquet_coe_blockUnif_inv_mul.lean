-- Prove2me | Theorems.hex_a3.hex_1e.Thm_GroundTheory_Automorphic_GodementJacquet_coe_blockUnif_inv_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.coe_blockUnif_inv_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:51:50.159984+00:00
-- url     : https://prove2.me/theorems/a31e5e60-c445-55df-82c7-1672a418d821
-- title:
--   Godement Jacquet: coe block Unif inv mul
-- statement:
--   The Godement Jacquet construction uses the coe block Unif inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZeta.lean#L224-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZeta.lean#L224-L228

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]

theorem GroundTheory.Automorphic.GodementJacquet.coe_blockUnif_inv_mul (b : Set.range β) (m : levi F n β) :
    (((blockUnif F b)⁻¹ : levi F n β) : GL (Fin n) F) *
      ((((blockUnif F b * m : levi F n β) : GL (Fin n) F)) : Matrix (Fin n) (Fin n) F) =
      ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by sorry
