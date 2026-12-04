-- Prove2me | Theorems.hex_98.hex_ff.Thm_P2M_GlobalTheory_LeviCut_GridProof_commute_proj__6bc83620ee68
-- name    : P2M_GlobalTheory_LeviCut_GridProof_commute_proj__6bc83620ee68
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:11:59.986948+00:00
-- url     : https://prove2.me/theorems/98ffd794-d2f5-5a13-b706-8035b6e04ade
-- title:
--   P2 M Global Theory Levi Cut Grid Proof commute proj  6bc83620ee68: P2 M Global Theory Levi Cut Grid Proof commute proj  6bc83620ee68
-- statement:
--   The P2 M Global Theory Levi Cut Grid Proof commute proj  6bc83620ee68 construction uses the P2 M Global Theory Levi Cut Grid Proof commute proj  6bc83620ee68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L27-L30

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]

theorem P2M_GlobalTheory_LeviCut_GridProof_commute_proj__6bc83620ee68 {A : Type} [Ring A] [Algebra ℚ A] {f X Y : A} (h : ∀ k : ℕ, Commute f (Y ^ k * X ^ k))
    (K j : ℕ) : Commute f (proj K j X Y) := by sorry

alias «GlobalTheory».«LeviCut».«GridProof».«commute_proj'» := P2M_GlobalTheory_LeviCut_GridProof_commute_proj__6bc83620ee68
