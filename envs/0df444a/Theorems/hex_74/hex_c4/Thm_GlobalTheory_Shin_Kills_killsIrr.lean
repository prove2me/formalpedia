-- Prove2me | Theorems.hex_74.hex_c4.Thm_GlobalTheory_Shin_Kills_killsIrr
-- name    : GlobalTheory.Shin.Kills.killsIrr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:31.838176+00:00
-- url     : https://prove2.me/theorems/74c4a7f5-7f17-5163-938b-cfd67352f244
-- title:
--   Kills: kills Irr
-- statement:
--   The Kills construction uses the kills Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L23-L24

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin
open Polynomial GlobalTheory.CuspGL
open scoped Classical

theorem GlobalTheory.Shin.Kills.killsIrr {G : Type} [Group G] [Finite G] {φ Y : G → ℂ} (h : Kills φ Y) : KillsIrr φ Y := by sorry
