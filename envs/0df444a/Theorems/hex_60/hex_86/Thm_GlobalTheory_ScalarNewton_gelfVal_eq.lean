-- Prove2me | Theorems.hex_60.hex_86.Thm_GlobalTheory_ScalarNewton_gelfVal_eq
-- name    : GlobalTheory.ScalarNewton.gelfVal_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:46:16.361285+00:00
-- url     : https://prove2.me/theorems/6086d66b-0fe7-5007-9218-14bbaa0630b7
-- title:
--   Scalar Newton: gelf Val eq
-- statement:
--   The Scalar Newton construction uses the gelf Val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L50-L50

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_5a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalarCapelliTruncatedPerelomovPopov
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Finset Polynomial
open GlobalTheory GlobalTheory.ScalarNewton
open Matrix
variable (m : ℕ) (χ : Fin (m + 1) → ℂ)

theorem GlobalTheory.ScalarNewton.gelfVal_eq (k : ℕ) : GlobalTheory.Dec.gelfVal χ k = ∑ a, ∑ b, (amat m χ ^ k) a b := by sorry
