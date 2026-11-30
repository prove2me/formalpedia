-- Prove2me | Theorems.hex_b6.hex_cb.Thm_GlobalTheory_ScalarNewton_pmat_eq
-- name    : GlobalTheory.ScalarNewton.pmat_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:46:01.010394+00:00
-- url     : https://prove2.me/theorems/b6cb8814-e672-5ee1-a2fe-308243fd35c0
-- title:
--   Scalar Newton: pmat eq
-- statement:
--   The Scalar Newton construction uses the pmat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L67-L73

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

theorem GlobalTheory.ScalarNewton.pmat_eq : pmat m χ = (X - C (m : ℂ)) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ[X]) + (amat m χ).map C := by sorry
