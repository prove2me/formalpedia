-- Prove2me | Theorems.hex_ce.hex_b9.Thm_GlobalTheory_TaylorInj_iterOp_single
-- name    : GlobalTheory.TaylorInj.iterOp_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:04.388392+00:00
-- url     : https://prove2.me/theorems/ceb92c17-91c8-5ce3-b705-377646bfa9b1
-- title:
--   Taylor Inj: iter Op single
-- statement:
--   The Taylor Inj construction uses the iter Op single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L19-L28

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TaylorInj

theorem GlobalTheory.TaylorInj.iterOp_single {A : Type} {n : ℕ} (ds : Fin n → A → A) (a : Fin n) (f : A) :
    iterOp ds (Finsupp.single a 1) f = ds a f := by sorry
