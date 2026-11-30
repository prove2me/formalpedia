-- Prove2me | Theorems.hex_4a.hex_e3.Thm_Formalism_MainNotions_flipTwoThree_gauss1
-- name    : Formalism.MainNotions.flipTwoThree.gauss1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:03:52.724109+00:00
-- url     : https://prove2.me/theorems/4ae309ff-472e-5868-ab0c-f28e14e7e815
-- title:
--   flip Two Three: gauss1
-- statement:
--   The flip Two Three construction uses the gauss1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2556-L2575
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2556-L2575

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open MeasureTheory

theorem Formalism.MainNotions.flipTwoThree.gauss1 (a : ℝ) (ha : 0 < a) (p : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ (2 * p) * Real.exp (-(a * ‖z‖ ^ 2))) ∧
    ∫ z : ℂ, ‖z‖ ^ (2 * p) * Real.exp (-(a * ‖z‖ ^ 2)) = (p.factorial : ℝ) * (a ^ (p + 1))⁻¹ * Real.pi := by sorry
