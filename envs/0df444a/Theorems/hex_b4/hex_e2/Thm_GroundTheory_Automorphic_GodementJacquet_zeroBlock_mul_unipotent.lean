-- Prove2me | Theorems.hex_b4.hex_e2.Thm_GroundTheory_Automorphic_GodementJacquet_zeroBlock_mul_unipotent
-- name    : GroundTheory.Automorphic.GodementJacquet.zeroBlock_mul_unipotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:33:07.729219+00:00
-- url     : https://prove2.me/theorems/b4e2ff24-3a6e-5a18-b0d9-0c563d9f59cf
-- title:
--   Godement Jacquet: zero Block mul unipotent
-- statement:
--   The Godement Jacquet construction uses the zero Block mul unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L601-L629
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L601-L629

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

theorem GroundTheory.Automorphic.GodementJacquet.zeroBlock_mul_unipotent {b : Set.range β} {i₀ : Fin n} (hi₀ : blockOf β i₀ = b)
    (m : levi F n β) {u : levi F n β}
    (hu : (u : GL (Fin n) F) ∈ unipotentRadical F n (splitFun {i₀})) :
    zeroBlock b (((m * u : levi F n β) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      zeroBlock b ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by sorry
