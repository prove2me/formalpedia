-- Prove2me | Theorems.hex_ba.hex_cf.Thm_GlobalTheory_TqPerm_exists_rep
-- name    : GlobalTheory.TqPerm.exists_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:53.753805+00:00
-- url     : https://prove2.me/theorems/bacfbbf5-9616-549a-bd71-c71797e8149c
-- title:
--   Tq Perm: exists rep
-- statement:
--   The Tq Perm construction uses the exists rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTqRepresentativesRightMulPermutesCosets.lean#L102-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTqRepresentativesRightMulPermutesCosets.lean#L102-L158

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesRightMulPermutesCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.TqPerm

theorem GlobalTheory.TqPerm.exists_rep {N l q : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N * l) {σ : SL(2, ℤ)}
    (hσ : IsDiam N l (q : ZMod N) σ) {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : InDelta N l q M) :
    ∃ (k : Fin (q + 1)) (g : Lev N l), M = mat g * tqFam q σ k := by sorry
