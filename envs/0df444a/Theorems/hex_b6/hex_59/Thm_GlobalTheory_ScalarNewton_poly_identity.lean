-- Prove2me | Theorems.hex_b6.hex_59.Thm_GlobalTheory_ScalarNewton_poly_identity
-- name    : GlobalTheory.ScalarNewton.poly_identity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:46:04.618417+00:00
-- url     : https://prove2.me/theorems/b659690e-e319-5c7f-903f-64ef842c5f29
-- title:
--   Scalar Newton: poly identity
-- statement:
--   The Scalar Newton construction uses the poly identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L115-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L115-L154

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

theorem GlobalTheory.ScalarNewton.poly_identity (m N : ℕ) (χ : Fin (m + 1) → ℂ) :
    (X - C (m : ℂ)) ^ (N + 1) * ((pmat m χ + Matrix.of fun _ _ => (1 : ℂ[X])).det - (pmat m χ).det) -
      (pmat m χ).det * ∑ k ∈ range (N + 1), (-1) ^ k * (X - C (m : ℂ)) ^ (N - k) * C (GlobalTheory.Dec.gelfVal χ k) =
    (-1) ^ (N + 1) * ∑ a, ∑ b, ((pmat m χ).adjugate * ((amat m χ).map C) ^ (N + 1)) a b := by sorry
