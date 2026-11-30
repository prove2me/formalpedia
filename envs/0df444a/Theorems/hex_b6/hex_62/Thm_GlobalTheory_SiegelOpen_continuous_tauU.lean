-- Prove2me | Theorems.hex_b6.hex_62.Thm_GlobalTheory_SiegelOpen_continuous_tauU
-- name    : GlobalTheory.SiegelOpen.continuous_tauU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:47.437618+00:00
-- url     : https://prove2.me/theorems/b662eba5-acbd-41c4-a19c-b38107bc20c8
-- title:
--   Siegel Open: continuous tau U
-- statement:
--   The Siegel Open construction uses the continuous tau U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPeriodMapSimplyConnected.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPeriodMapSimplyConnected.lean#L11-L13

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SiegelOpen
open GlobalTheory

theorem GlobalTheory.SiegelOpen.continuous_tauU (g : ℕ) : Continuous (tauU (g := g)) := by sorry
