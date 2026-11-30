-- Prove2me | Theorems.hex_d1.hex_89.Thm_GlobalTheory_FamilyFourier_ch_single
-- name    : GlobalTheory.FamilyFourier.ch_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:32:23.742917+00:00
-- url     : https://prove2.me/theorems/d189f5ac-0eda-4eda-bf7f-34321979131c
-- title:
--   Family Fourier: ch single
-- statement:
--   The Family Fourier construction uses the ch single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChSingle.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChSingle.lean#L21-L27

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.FamilyFourier

theorem GlobalTheory.FamilyFourier.ch_single {g : ℕ} (n : Fin g → ℤ) (i : Fin g) : ch n (Pi.single i 1) = 1 := by sorry
