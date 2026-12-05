-- Prove2me | Theorems.hex_6b.hex_ad.Thm_GlobalTheory_TorFin_NilAdj_exp_sub_one_eq
-- name    : GlobalTheory.TorFin.NilAdj.exp_sub_one_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:16:40.245949+00:00
-- url     : https://prove2.me/theorems/6bad4247-ece1-5367-b64a-26a458b96ae6
-- title:
--   Nil Adj: exp sub one eq
-- statement:
--   The Nil Adj construction uses the exp sub one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilradicalAdjointExpStable.lean#L68-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilradicalAdjointExpStable.lean#L68-L81

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.NilAdj

theorem GlobalTheory.TorFin.NilAdj.exp_sub_one_eq {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ} (h : Y * Y * Y = 0) :
    NormedSpace.exp Y - 1 = Y + (1 / 2 : ℂ) • (Y * Y) := by sorry
