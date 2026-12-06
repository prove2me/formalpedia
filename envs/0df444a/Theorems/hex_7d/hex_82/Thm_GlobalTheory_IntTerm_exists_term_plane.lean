-- Prove2me | Theorems.hex_7d.hex_82.Thm_GlobalTheory_IntTerm_exists_term_plane
-- name    : GlobalTheory.IntTerm.exists_term_plane
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:19:38.546744+00:00
-- url     : https://prove2.me/theorems/7d82b7fa-ae57-569d-9d51-7ecb6823a723
-- title:
--   Int Term: exists term plane
-- statement:
--   The Int Term construction uses the exists term plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L377-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L377-L383

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.IntTerm.exists_term_plane (σ : E →+* E) (hσ : ∀ x, σ (σ x) = x) {g : ℕ} (hg : g ≠ 0) :
    ∃ t : Term (r := 0) σ !![1, 0; 0, -1] (1 + 2 * g) g !![0; 1], t.generic ∧ t.G = (g : E) ^ 2 ∧ ¬ t.inS := by sorry
