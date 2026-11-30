-- Prove2me | Theorems.hex_7b.hex_ce.Thm_GlobalTheory_ArtinFix_le_ker_restr
-- name    : GlobalTheory.ArtinFix.le_ker_restr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:43:42.400118+00:00
-- url     : https://prove2.me/theorems/7bce3e31-cf08-5682-807a-a9b5846a8d16
-- title:
--   Artin Fix: le ker restr
-- statement:
--   The Artin Fix construction uses the le ker restr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemClosureOfFixed.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemClosureOfFixed.lean#L63-L67

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_a1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemClosureOfFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.ArtinFix
variable {K G : Type} [Field K] [Group G] (ρ : G →* RingAut K)
variable (Δ : Subgroup G)

theorem GlobalTheory.ArtinFix.le_ker_restr [Δ.Normal] : Δ ≤ (restr ρ Δ).ker := by sorry
