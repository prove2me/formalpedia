-- Prove2me | Theorems.hex_9c.hex_c8.Thm_Formalism_MainNotions_J_numeric_log_square_estimate
-- name    : Formalism.MainNotions.J.numeric_log_square_estimate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:11:22.043847+00:00
-- url     : https://prove2.me/theorems/9cc8db53-85e1-540c-a7be-907cf696c10a
-- title:
--   J: numeric log square estimate
-- statement:
--   The J construction uses the numeric log square estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/FamilyAuxiliaryPrimeSize.lean#L141-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/FamilyAuxiliaryPrimeSize.lean#L141-L228

import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_10.hex_05.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_LogEightBound_ProgTwo
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.numeric_log_square_estimate (ε : ℝ) (hε : 0 < ε) (C C₁ κ : ℝ) (hC : 0 < C) (hC₁ : 0 < C₁) : ∃ x0 : ℝ, ∀ x ≥ x0, 1 < x →
    ∀ ω t : ℝ, 0 ≤ ω → 0 ≤ t →
    ω * Real.log 2 ≤ (Real.log 4 + 2 * (2 + 8 * ε + ε / 100) * Real.log x + 2 * x ^ (ε / 5 + ε / 100)) + 2 * x ^ ε + κ +
      x ^ (ε / 5 + ε / 100) →
    t ≤ C₁ * Real.log (2 * (ω + 3)) ^ 2 +
      (Real.log 4 + 2 * (2 + 8 * ε + ε / 100) * Real.log x + 2 * x ^ (ε / 5 + ε / 100)) →
    C * t ^ 2 ≤ x ^ ε := by sorry
