-- Prove2me | Theorems.hex_50.hex_34.Thm_GlobalTheory_TwistRowType_mem_parL
-- name    : GlobalTheory.TwistRowType.mem_parL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:41:37.568152+00:00
-- url     : https://prove2.me/theorems/50347d69-323f-5dd3-9308-e4d354b19e3d
-- title:
--   Twist Row Type: mem par L
-- statement:
--   The Twist Row Type construction uses the mem par L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaQuotientCharMulInvEqOne.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaQuotientCharMulInvEqOne.lean#L44-L48

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TwistRowType
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]

theorem GlobalTheory.TwistRowType.mem_parL (P : HeightOneSpectrum (𝓞 E)) (q kj n : ℕ) (x : Sp E (n + 0)) :
    x ∈ LocE.parL P q kj n 0 ↔
      ∀ i : Fin (n + 0), IntAt P (((q : E) ^ (if kj ≤ i.1 ∧ i.1 < n then (1 : ℤ) else 0))⁻¹ * x i) := by sorry
