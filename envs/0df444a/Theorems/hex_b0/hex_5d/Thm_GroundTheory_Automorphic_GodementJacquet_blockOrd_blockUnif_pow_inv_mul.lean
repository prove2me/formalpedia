-- Prove2me | Theorems.hex_b0.hex_5d.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_blockUnif_pow_inv_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.blockOrd_blockUnif_pow_inv_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:41:47.669554+00:00
-- url     : https://prove2.me/theorems/b05d1afe-b88e-5855-a3f4-840d3e5ecd5a
-- title:
--   Godement Jacquet: block Ord block Unif pow inv mul
-- statement:
--   The Godement Jacquet construction uses the block Ord block Unif pow inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaConv.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaConv.lean#L104-L108

import Mathlib
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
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
open Matrix GLnLocal Parabolic MeasureTheory
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]

theorem GroundTheory.Automorphic.GodementJacquet.blockOrd_blockUnif_pow_inv_mul (b b' : Set.range β) (j : ℕ) (m : levi F n β) :
    blockOrd F b' ((blockUnif F b ^ j)⁻¹ * m) =
      blockOrd F b' m - if b' = b then (j : ℤ) * blockSize β b else 0 := by sorry
