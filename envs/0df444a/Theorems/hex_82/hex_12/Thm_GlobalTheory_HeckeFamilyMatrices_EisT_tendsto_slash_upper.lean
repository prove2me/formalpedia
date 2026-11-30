-- Prove2me | Theorems.hex_82.hex_12.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_tendsto_slash_upper
-- name    : GlobalTheory.HeckeFamilyMatrices.EisT.tendsto_slash_upper
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:06:41.192632+00:00
-- url     : https://prove2.me/theorems/82126ffa-e9d2-57e1-8072-3fcb450c7715
-- title:
--   Eis T: tendsto slash upper
-- statement:
--   The Eis T construction uses the tendsto slash upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L150-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L150-L174

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise

theorem GlobalTheory.HeckeFamilyMatrices.EisT.tendsto_slash_upper : ∀ (k : ℤ) (F : ℍ → ℂ) (c : ℂ) (g b d : ℤ), 0 < g → 0 < d → Tendsto F atImInfty (𝓝 c) →
  Tendsto (F ∣[k] toGL !![g, b; 0, d]) atImInfty (𝓝 (((g * d : ℤ) : ℂ) ^ (k - 1) * ((d : ℤ) : ℂ) ^ (-k) * c)) := by sorry
