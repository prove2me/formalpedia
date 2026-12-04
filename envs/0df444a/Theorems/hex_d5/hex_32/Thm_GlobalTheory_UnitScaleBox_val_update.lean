-- Prove2me | Theorems.hex_d5.hex_32.Thm_GlobalTheory_UnitScaleBox_val_update
-- name    : GlobalTheory.UnitScaleBox.val_update
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:54:05.105149+00:00
-- url     : https://prove2.me/theorems/d532e07c-7b94-59a4-91bd-0fa8657dcf49
-- title:
--   Unit Scale Box: val update
-- statement:
--   The Unit Scale Box construction uses the val update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUnitBoxInvariant.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUnitBoxInvariant.lean#L18-L22

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_e7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUnitBoxInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
open GlobalTheory GlobalTheory.UnitScaleBox

theorem GlobalTheory.UnitScaleBox.val_update {k : Type} [Field k] [ValuativeRel k] {m : ℕ} (i₀ : Fin m) (t : k) (ht : valuation k t = 1)
    (i : Fin m) : valuation k (Function.update (1 : Fin m → k) i₀ t i) = 1 := by sorry
