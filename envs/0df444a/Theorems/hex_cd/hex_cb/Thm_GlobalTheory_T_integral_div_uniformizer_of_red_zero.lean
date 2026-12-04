-- Prove2me | Theorems.hex_cd.hex_cb.Thm_GlobalTheory_T_integral_div_uniformizer_of_red_zero
-- name    : GlobalTheory.T.integral_div_uniformizer_of_red_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:20:46.816805+00:00
-- url     : https://prove2.me/theorems/cdcb9e32-8baf-51e4-957f-8699238de29d
-- title:
--   T: integral div uniformizer of red zero
-- statement:
--   The T construction uses the integral div uniformizer of red zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralDivUniformizerOfRedZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralDivUniformizerOfRedZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_div_uniformizer_of_red_zero : ∀ (X : Fields) (Pr : Primes X), X.Ok → Pr.Ok → ∀ w ∈ Pr.vGs, ∀ a : X.E, IntAt w a → redP w a = 0 → IntAt w (a / (qOf w : X.E)) := by sorry
