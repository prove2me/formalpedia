-- Prove2me | Theorems.hex_b3.hex_61.Thm_GlobalTheory_Published_TemperedSub_pairing_rho_four
-- name    : GlobalTheory.Published.TemperedSub.pairing_rho_four
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:15:16.783513+00:00
-- url     : https://prove2.me/theorems/b3614718-60da-57d3-8b6a-efd44dfb950a
-- title:
--   Tempered Sub: pairing rho four
-- statement:
--   The Tempered Sub construction uses the pairing rho four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConclusionOfStepsOne.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConclusionOfStepsOne.lean#L69-L73

import Mathlib
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentation
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclusionOfStepsOne
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.TemperedSub
variable {n a : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Published.TemperedSub.pairing_rho_four (x : ℝ) : pairing (fun _ : Fin 2 => 1) (rho 4 fun _ => 1) ![x, -x] = 2 * x := by sorry
