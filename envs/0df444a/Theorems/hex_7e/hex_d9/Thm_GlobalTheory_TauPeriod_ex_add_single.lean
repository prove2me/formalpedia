-- Prove2me | Theorems.hex_7e.hex_d9.Thm_GlobalTheory_TauPeriod_ex_add_single
-- name    : GlobalTheory.TauPeriod.ex_add_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:33:04.156647+00:00
-- url     : https://prove2.me/theorems/7ed9057f-d6b8-4e54-9c4e-0a3fb6257554
-- title:
--   Tau Period: ex add single
-- statement:
--   The Tau Period construction uses the ex add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableExpNegL1Norm.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableExpNegL1Norm.lean#L34-L42

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod

theorem GlobalTheory.TauPeriod.ex_add_single {g : ℕ} (n : Fin g → ℤ) (z : Fin g → ℂ) (j : Fin g) :
    ex n (z + Pi.single j 1) = ex n z := by sorry
