-- Prove2me | Theorems.hex_85.hex_08.Thm_GlobalTheory_CapBound_cap_le
-- name    : GlobalTheory.CapBound.cap_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:35:57.704181+00:00
-- url     : https://prove2.me/theorems/85086a56-225a-5da4-bf56-b56d7880fb75
-- title:
--   Cap Bound: cap le
-- statement:
--   The Cap Bound construction uses the cap le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CapLe.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CapLe.lean#L28-L45

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyPlacesOfRecord
import Definitions.hex_d4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemTopPlaces
import Definitions.hex_67.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.CapBound

theorem GlobalTheory.CapBound.cap_le : ∀ {eps : ℝ} (Fm : FamP eps), ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x, ∀ (u : (Fm.D x i).what₂.Word), ∀ j < (Fm.D x i).R.m, ∀ (z : Bool × HH (Fm.D x i)), (if IsTopPl (Fm.D x i) z then (((nuD (Fm.D x i) u j z).rowLen 1 : ℕ) : ℝ) else (((nuD (Fm.D x i) u j z).rowLen 0 : ℕ) : ℝ)) ≤ fillG (Fm.Gx x i) (bL (Fm.L x i)) (j + 1) z + cG (Fm.L x i) := by sorry
