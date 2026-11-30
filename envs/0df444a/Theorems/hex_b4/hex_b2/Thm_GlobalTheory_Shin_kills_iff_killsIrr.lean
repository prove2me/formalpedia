-- Prove2me | Theorems.hex_b4.hex_b2.Thm_GlobalTheory_Shin_kills_iff_killsIrr
-- name    : GlobalTheory.Shin.kills_iff_killsIrr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:15:07.356207+00:00
-- url     : https://prove2.me/theorems/b4b285e3-57c6-4825-8c47-d63194e144b3
-- title:
--   Shin: kills iff kills Irr
-- statement:
--   The Shin construction uses the kills iff kills Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L114-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L114-L146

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

theorem GlobalTheory.Shin.kills_iff_killsIrr {G : Type} [Group G] [Finite G] (φ : G → ℂ) {Y : G → ℂ} (hY : GlobalTheory.BI.IsChar ℂ ℂ Y) :
    Kills φ Y ↔ KillsIrr φ Y := by sorry
