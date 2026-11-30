-- Prove2me | Theorems.hex_b3.hex_63.Thm_GroundTheory_Automorphic_GodementJacquet_sum_fiber_bounds
-- name    : GroundTheory.Automorphic.GodementJacquet.sum_fiber_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:31:21.753206+00:00
-- url     : https://prove2.me/theorems/b3638dc3-0628-599a-ac0f-283096a42056
-- title:
--   Godement Jacquet: sum fiber bounds
-- statement:
--   The Godement Jacquet construction uses the sum fiber bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L403-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L403-L416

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

theorem GroundTheory.Automorphic.GodementJacquet.sum_fiber_bounds {b : Set.range β} {μ c : Fin n → ℤ} {N : ℕ}
    (hc : ∀ i j, β i = β j → c i = c j) (hμ : ∀ i, c i ≤ μ i ∧ μ i ≤ c i + N) {i : Fin n}
    (hi : blockOf β i = b) :
    (blockSize β b : ℤ) * c i ≤ ∑ l : Fiber β b, μ l.1 ∧
      ∑ l : Fiber β b, μ l.1 ≤ (blockSize β b : ℤ) * (c i + N) := by sorry
