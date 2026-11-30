-- Prove2me | Theorems.hex_5f.hex_78.Thm_GlobalTheory_TqPerm_tqFam_inj
-- name    : GlobalTheory.TqPerm.tqFam_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:57.011846+00:00
-- url     : https://prove2.me/theorems/5f78f9d6-98a8-5a09-9fc1-0023444bed2d
-- title:
--   Tq Perm: tq Fam inj
-- statement:
--   The Tq Perm construction uses the tq Fam inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTqRepresentativesRightMulPermutesCosets.lean#L160-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTqRepresentativesRightMulPermutesCosets.lean#L160-L181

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

theorem GlobalTheory.TqPerm.tqFam_inj {q : ℕ} (hq : q.Prime) (σ h : SL(2, ℤ)) {i k : Fin (q + 1)}
    (e : tqFam q σ i = mat h * tqFam q σ k) : i = k := by sorry
