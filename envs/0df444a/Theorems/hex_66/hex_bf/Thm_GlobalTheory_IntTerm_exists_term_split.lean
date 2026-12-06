-- Prove2me | Theorems.hex_66.hex_bf.Thm_GlobalTheory_IntTerm_exists_term_split
-- name    : GlobalTheory.IntTerm.exists_term_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:20:03.712218+00:00
-- url     : https://prove2.me/theorems/66bfe2e7-afc0-5254-9d0e-2fad27c8e114
-- title:
--   Int Term: exists term split
-- statement:
--   The Int Term construction uses the exists term split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L385-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L385-L396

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

theorem GlobalTheory.IntTerm.exists_term_split (σ : E →+* E) (hσ : ∀ x, σ (σ x) = x) (τ : E →+* ℂ)
    (hτ : ∀ x, τ (σ x) = starRingEnd ℂ (τ x)) {g : ℕ} (hg : g ≠ 0) :
    (∃ t : Term σ (Inhab.splitJ E) (1 + 2 * g) g (Inhab.splitP E), t.generic) ∧
      ∃ t : Term σ (Inhab.splitJ E) 1 g (Inhab.splitP E), t.isId := by sorry
