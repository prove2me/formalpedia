-- Prove2me | Theorems.hex_bc.hex_48.Thm_GlobalTheory_BoxMove_val_mul_mul_le
-- name    : GlobalTheory.BoxMove.val_mul_mul_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:56:46.88323+00:00
-- url     : https://prove2.me/theorems/bc481a3a-d7ad-5bcf-bc98-0b38cb9d98c7
-- title:
--   Box Move: val mul mul le
-- statement:
--   The Box Move construction uses the val mul mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralGlBoxTransform.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralGlBoxTransform.lean#L7-L27

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGlBoxTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
open GlobalTheory GlobalTheory.BoxMove

theorem GlobalTheory.BoxMove.val_mul_mul_le {k : Type} [Field k] [ValuativeRel k] {a b c e : ℕ}
    (P : Matrix (Fin a) (Fin b) k) (M : Matrix (Fin b) (Fin c) k) (Q : Matrix (Fin c) (Fin e) k)
    (γ : ValueGroupWithZero k)
    (hP : ∀ i j, valuation k (P i j) ≤ 1) (hM : ∀ i j, valuation k (M i j) ≤ γ)
    (hQ : ∀ i j, valuation k (Q i j) ≤ 1) :
    ∀ i j, valuation k ((P * M * Q) i j) ≤ γ := by sorry
