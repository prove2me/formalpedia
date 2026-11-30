-- Prove2me | Theorems.hex_8e.hex_a1.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_tq_sub_smul_cuspForm
-- name    : GlobalTheory.HeckeFamilyMatrices.EisT.tq_sub_smul_cuspForm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:06:41.681874+00:00
-- url     : https://prove2.me/theorems/8ea181a8-7b49-502c-939a-e71fe66371f9
-- title:
--   Eis T: tq sub smul cusp Form
-- statement:
--   The Eis T construction uses the tq sub smul cusp Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L351-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L351-L396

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

theorem GlobalTheory.HeckeFamilyMatrices.EisT.tq_sub_smul_cuspForm : ∀ (N l k : ℕ), 5 ≤ N → l.Prime → ¬ l ∣ N → 3 ≤ k → ∀ (q : ℕ) (σ : SL(2, ℤ)), q.Prime →
    q % (N * l) = 1 → IsDiam N l (q : ZMod N) σ →
    ∀ f : ModularForm (Lev N l) (k : ℤ), ∃ h : CuspForm (Lev N l) (k : ℤ),
      ⇑h = TqF (k : ℤ) q σ ⇑f - ((1 : ℂ) + (q : ℂ) ^ (k - 1)) • ⇑f := by sorry
