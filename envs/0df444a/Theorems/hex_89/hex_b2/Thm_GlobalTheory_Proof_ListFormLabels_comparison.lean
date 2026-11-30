-- Prove2me | Theorems.hex_89.hex_b2.Thm_GlobalTheory_Proof_ListFormLabels_comparison
-- name    : GlobalTheory.Proof.ListFormLabels.comparison
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:48.894149+00:00
-- url     : https://prove2.me/theorems/89b20b21-5d3b-5a3f-bbb3-ef26af4f51d9
-- title:
--   List Form Labels: comparison
-- statement:
--   The List Form Labels construction uses the comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ListFormLabels.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ListFormLabels.lean#L89-L94

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ListFormLabels
open Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal

theorem GlobalTheory.Proof.ListFormLabels.comparison (D : D7) :
    (Formalism.MainNotions.ArithmeticCylinders.ArchimedeanSignatureMatching D ↔ ∀ σ k v, ListFormAt D σ k v) ∧
    (LabelsAndTameInertia D ↔ ∀ σ, D.nd.goodRow σ → ∀ k v, ListFormAt D σ k v) ∧
    (Formalism.MainNotions.ArithmeticCylinders.ArchimedeanSignatureMatching D → LabelsAndTameInertia D) ∧
    (GoodFTAll D → (Formalism.MainNotions.ArithmeticCylinders.ArchimedeanSignatureMatching D ↔ LabelsAndTameInertia D)) := by sorry
