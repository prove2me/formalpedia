-- Prove2me | Theorems.hex_7f.hex_55.Thm_GlobalTheory_GJInt_mem_intM_blk
-- name    : GlobalTheory.GJInt.mem_intM_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:54:10.032005+00:00
-- url     : https://prove2.me/theorems/7f554e38-6655-53e2-a510-d1311d02cfad
-- title:
--   GJInt: mem int M blk
-- statement:
--   The GJInt construction uses the mem int M blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralDetPowIntegerMatricesFinite.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralDetPowIntegerMatricesFinite.lean#L18-L22

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_ee.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAbsPowIntegersFiniteStatement
import Definitions.hex_55.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAffineAbsPowBoundStatement
import Definitions.hex_4d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMatrixFirstRowColumnStatement
import Definitions.hex_b7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralDetPowIntegerMatricesFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
open scoped ENNReal
open GlobalTheory GlobalTheory.GJInt

theorem GlobalTheory.GJInt.mem_intM_blk {k : Type} [Field k] [ValuativeRel k] {n : ℕ} (x : k) (u v : Fin n → k) (M : Matrix (Fin n) (Fin n) k) :
    Matrix.of (Fin.cons (Fin.cons x u : Fin (n + 1) → k) (fun i => (Fin.cons (v i) (M i) : Fin (n + 1) → k))) ∈ intM k (Fin (n + 1)) (Fin (n + 1)) ↔
      x ∈ 𝒪[k] ∧ (∀ j, u j ∈ 𝒪[k]) ∧ (∀ i, v i ∈ 𝒪[k]) ∧ M ∈ intM k (Fin n) (Fin n) := by sorry
