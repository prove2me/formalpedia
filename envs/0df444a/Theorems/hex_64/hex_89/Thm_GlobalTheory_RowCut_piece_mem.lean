-- Prove2me | Theorems.hex_64.hex_89.Thm_GlobalTheory_RowCut_piece_mem
-- name    : GlobalTheory.RowCut.piece_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:17.324905+00:00
-- url     : https://prove2.me/theorems/64893060-70c9-5bf8-a83d-577efe380740
-- title:
--   Row Cut: piece mem
-- statement:
--   The Row Cut construction uses the piece mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L87-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L87-L100

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Topology Matrix
noncomputable section
open GlobalTheory GlobalTheory.RowCut
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n m : ℕ}
variable {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.RowCut.piece_mem {Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ} (hΦ : Φ ∈ GlobalTheory.SplitWeil.SB _)
    (hrow : ∀ y X, X 0 = 0 → Φ (y, X) = 0) (i : Fin (m + 1)) :
    piece Φ i ∈ GlobalTheory.SplitWeil.SB _ := by sorry
