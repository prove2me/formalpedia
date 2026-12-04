-- Prove2me | Theorems.hex_56.hex_7f.Thm_P2M_GlobalTheory_ProdReorder_ind__line_left_ba52e2934722
-- name    : P2M_GlobalTheory_ProdReorder_ind__line_left_ba52e2934722
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:44:44.359982+00:00
-- url     : https://prove2.me/theorems/567f3458-17dc-5fc6-95f7-67205ff2c483
-- title:
--   P2 M Global Theory Prod Reorder ind  line left ba52e2934722: P2 M Global Theory Prod Reorder ind  line left ba52e2934722
-- statement:
--   The P2 M Global Theory Prod Reorder ind  line left ba52e2934722 construction uses the P2 M Global Theory Prod Reorder ind  line left ba52e2934722 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParabolicInductionTwoBlocksEmptyProductLeft.lean#L14-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParabolicInductionTwoBlocksEmptyProductLeft.lean#L14-L76

import Mathlib
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_d0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTwoBlocksEmptyProductLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ProdReorder
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ProdReorder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_ProdReorder_ind__line_left_ba52e2934722 {r : ℕ} (h : 0 + r = r) {M V : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 0) k) M) (κ : M ≃ₗ[ℂ] ℂ)
    (π : Representation ℂ (GL (Fin r) k) V) (hπ : IsSmooth π) :
    Nonempty ((ind₂ (stdSum h) (extTensor σ π)).Equiv π) := by sorry

alias «GlobalTheory».«ProdReorder».«ind₂_line_left» := P2M_GlobalTheory_ProdReorder_ind__line_left_ba52e2934722
