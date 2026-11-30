-- Prove2me | Theorems.hex_9f.hex_54.Thm_GlobalTheory_DieudonneTest_finrank_add
-- name    : GlobalTheory.DieudonneTest.finrank_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:27:56.288359+00:00
-- url     : https://prove2.me/theorems/9f54244c-5cf7-5098-adf9-c77649d41491
-- title:
--   Dieudonne Test: finrank add
-- statement:
--   The Dieudonne Test construction uses the finrank add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SettingInhabited.lean#L162-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SettingInhabited.lean#L162-L171

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal CategoryTheory Opposite Function
open GlobalTheory GlobalTheory.DieudonneTest
open PDivGroup Sandwich Dieudonne
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

theorem GlobalTheory.DieudonneTest.finrank_add [IsDomain O] {ε : PreTilt O p} (h : CovariantDieudonneAt ε)
    (G : PDivGroup p O) :
    Module.finrank O G.dual.omega + Module.finrank O G.Lie = G.height := by sorry
