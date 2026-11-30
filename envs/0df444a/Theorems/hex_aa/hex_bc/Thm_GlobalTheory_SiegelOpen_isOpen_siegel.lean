-- Prove2me | Theorems.hex_aa.hex_bc.Thm_GlobalTheory_SiegelOpen_isOpen_siegel
-- name    : GlobalTheory.SiegelOpen.isOpen_siegel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:42.937826+00:00
-- url     : https://prove2.me/theorems/aabcd05e-45ff-48b5-ba66-89670b699bea
-- title:
--   Siegel Open: is Open siegel
-- statement:
--   The Siegel Open construction uses the is Open siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPeriodMapSimplyConnected.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPeriodMapSimplyConnected.lean#L20-L24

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

theorem GlobalTheory.SiegelOpen.isOpen_siegel (g : ℕ) : IsOpen (siegel g) := by sorry
