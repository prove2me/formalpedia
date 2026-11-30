-- Prove2me | Theorems.hex_b8.hex_a3.Thm_GlobalTheory_FinGL_LeviWh_exists_gl_vecMul_eq_single_of_ne
-- name    : GlobalTheory.FinGL.LeviWh.exists_gl_vecMul_eq_single_of_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:21:52.901874+00:00
-- url     : https://prove2.me/theorems/b8a30818-2f02-4bf2-8c0b-d5d24074df6e
-- title:
--   Levi Wh: exists gl vec Mul eq single of ne
-- statement:
--   The Levi Wh construction uses the exists gl vec Mul eq single of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockTriVecMulEqSinglePred.lean#L26-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockTriVecMulEqSinglePred.lean#L26-L57

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_e5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockTriVecMulEqSinglePred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh
open Formalism.L2.DIV Module Matrix

theorem GlobalTheory.FinGL.LeviWh.exists_gl_vecMul_eq_single_of_ne {F : Type} [Field F] {r : ℕ} (S : Fin r → Prop) (c : Fin r) (hc : S c)
    (l : Fin r → F) (hl : l c ≠ 0) (hS : ∀ i, l i ≠ 0 → S i) :
    ∃ h : GL (Fin r) F, (∀ i j, ¬ (S i ∧ S j) → (h : Matrix (Fin r) (Fin r) F) i j = (1 : Matrix (Fin r) (Fin r) F) i j) ∧
      Matrix.vecMul l (h : Matrix (Fin r) (Fin r) F) = Pi.single c 1 := by sorry
