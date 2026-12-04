-- Prove2me | Theorems.hex_82.hex_9f.Thm_GlobalTheory_IntTerm_map_Gq
-- name    : GlobalTheory.IntTerm.map_Gq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:57:45.408308+00:00
-- url     : https://prove2.me/theorems/829f05eb-097d-52c7-bd76-78b623abc750
-- title:
--   Int Term: map Gq
-- statement:
--   The Int Term construction uses the map Gq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L152-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L152-L154

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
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
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J s Y : Matrix (Fin n) (Fin n) E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {u v A Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E}

theorem GlobalTheory.IntTerm.map_Gq (hσ : ∀ x, σ (σ x) = x) {T T' : E} (hT : σ T = T) (hT' : σ T' = T') :
    σ (Gq σ T T' Z) = Gq σ T T' Z := by sorry
