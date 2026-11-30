-- Prove2me | Theorems.hex_bc.hex_eb.Thm_GlobalTheory_PeterssonFrameChange_Sim_mul
-- name    : GlobalTheory.PeterssonFrameChange.Sim.mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:48:51.450161+00:00
-- url     : https://prove2.me/theorems/bcebb2ab-c6ca-413b-8625-d8b50542d90e
-- title:
--   Sim: mul
-- statement:
--   The Sim construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsMeasurePreservingFrameChangeProportionalHe.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsMeasurePreservingFrameChangeProportionalHe.lean#L17-L22

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_2f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMeasurePreservingFrameChangeProportionalHe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeterssonFrameChange
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
variable {r : ℕ}

theorem GlobalTheory.PeterssonFrameChange.Sim.mul {S g h : Matrix (Fin r) (Fin r) ℂ} {c d : ℂ} (hg : Sim S g c) (hh : Sim S h d) :
    Sim S (g * h) (c * d) := by sorry
