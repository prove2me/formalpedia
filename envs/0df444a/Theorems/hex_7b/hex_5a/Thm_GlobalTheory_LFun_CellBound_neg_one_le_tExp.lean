-- Prove2me | Theorems.hex_7b.hex_5a.Thm_GlobalTheory_LFun_CellBound_neg_one_le_tExp
-- name    : GlobalTheory.LFun.CellBound.neg_one_le_tExp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:46:36.342671+00:00
-- url     : https://prove2.me/theorems/7b5a32e7-9ffa-58f1-a976-aa337f83622d
-- title:
--   Cell Bound: neg one le t Exp
-- statement:
--   The Cell Bound construction uses the neg one le t Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryIwasawaCellBoundSmallTorusDoubleCoset.lean#L168-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryIwasawaCellBoundSmallTorusDoubleCoset.lean#L168-L175

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.InertThetaCompare
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.CellBound

theorem GlobalTheory.LFun.CellBound.neg_one_le_tExp {n : ℕ} {a : Fin (n / 2) → ℤ} (h : ∀ i, |a i| ≤ 1) (j : Fin n) :
    -1 ≤ tExp n (n / 2) a j := by sorry
