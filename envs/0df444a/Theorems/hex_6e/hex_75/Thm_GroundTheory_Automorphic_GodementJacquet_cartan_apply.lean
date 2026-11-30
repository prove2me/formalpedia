-- Prove2me | Theorems.hex_6e.hex_75.Thm_GroundTheory_Automorphic_GodementJacquet_cartan_apply
-- name    : GroundTheory.Automorphic.GodementJacquet.cartan_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:32:12.116768+00:00
-- url     : https://prove2.me/theorems/6e75b5bc-b2ad-537d-a78b-824084ad3c71
-- title:
--   Godement Jacquet: cartan apply
-- statement:
--   The Godement Jacquet construction uses the cartan apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L395-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L395-L401

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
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
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}

theorem GroundTheory.Automorphic.GodementJacquet.cartan_apply (k₁ k₂ : GL (Fin n) F) (μ : Fin n → ℤ) (i j : Fin n) :
    ((k₁ * Cartan.diagPow F n μ * k₂ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      ∑ l, (k₁ : Matrix (Fin n) (Fin n) F) i l * (uniformizer F : F) ^ μ l *
        (k₂ : Matrix (Fin n) (Fin n) F) l j := by sorry
