-- Prove2me | Theorems.hex_bf.hex_6d.Thm_GlobalTheory_ResidueSpanLift_mem_smul_top_of_entries
-- name    : GlobalTheory.ResidueSpanLift.mem_smul_top_of_entries
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:01:55.576914+00:00
-- url     : https://prove2.me/theorems/bf6ddbfa-b92f-50dd-91c2-ce55f6bf4831
-- title:
--   Residue Span Lift: mem smul top of entries
-- statement:
--   The Residue Span Lift construction uses the mem smul top of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpanEqTopOfSpanResidueEqTop.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpanEqTopOfSpanResidueEqTop.lean#L7-L15

import Mathlib
import Definitions.hex_5f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanEqTopOfSpanResidueEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ResidueSpanLift
open IsLocalRing

theorem GlobalTheory.ResidueSpanLift.mem_smul_top_of_entries {O : Type} [CommRing O] {a : ℕ} (I : Ideal O)
    (X : Matrix (Fin a) (Fin a) O) (h : ∀ i j, X i j ∈ I) :
    X ∈ I • (⊤ : Submodule O (Matrix (Fin a) (Fin a) O)) := by sorry
