-- Prove2me | Theorems.hex_a6.hex_f4.Thm_GlobalTheory_AfPCpctDen_natCast_mul_apply
-- name    : GlobalTheory.AfPCpctDen.natCast_mul_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:16.98535+00:00
-- url     : https://prove2.me/theorems/a6f45d19-3fc2-5275-9dd4-c4fef7b2afc5
-- title:
--   Af PCpct Den: nat Cast mul apply
-- statement:
--   The Af PCpct Den construction uses the nat Cast mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonPosDenominatorOfIsCompactFiniteAdele.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonPosDenominatorOfIsCompactFiniteAdele.lean#L11-L13

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_e4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPosDenominatorOfIsCompactFiniteAdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GlobalTheory.LKTrip GlobalTheory.LKMid
open scoped TensorProduct Classical RestrictedProduct
open GlobalTheory GlobalTheory.AfPCpctDen

theorem GlobalTheory.AfPCpctDen.natCast_mul_apply {p : ℕ} (n : ℕ) (a : AfP p) (v : AwayP p) :
    (LevelExists.rp ((n : AfP p) * a)).1 v = (n : v.1.adicCompletion ℚ) * (LevelExists.rp a).1 v := by sorry
