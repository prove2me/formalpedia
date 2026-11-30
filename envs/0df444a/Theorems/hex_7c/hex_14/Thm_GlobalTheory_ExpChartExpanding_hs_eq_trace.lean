-- Prove2me | Theorems.hex_7c.hex_14.Thm_GlobalTheory_ExpChartExpanding_hs_eq_trace
-- name    : GlobalTheory.ExpChartExpanding.hs_eq_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:04:15.002053+00:00
-- url     : https://prove2.me/theorems/7c14b396-3ff8-418c-a2de-e28bb3bcfde1
-- title:
--   Exp Chart Expanding: hs eq trace
-- statement:
--   The Exp Chart Expanding construction uses the hs eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L148-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L148-L153

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding

theorem GlobalTheory.ExpChartExpanding.hs_eq_trace {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : hs g = ((g * gᴴ).trace).re := by sorry
