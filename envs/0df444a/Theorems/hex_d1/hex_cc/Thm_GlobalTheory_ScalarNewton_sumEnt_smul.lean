-- Prove2me | Theorems.hex_d1.hex_cc.Thm_GlobalTheory_ScalarNewton_sumEnt_smul
-- name    : GlobalTheory.ScalarNewton.sumEnt_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:46:06.016305+00:00
-- url     : https://prove2.me/theorems/d1ccf8c9-1320-55c5-9659-61416abcb1dd
-- title:
--   Scalar Newton: sum Ent smul
-- statement:
--   The Scalar Newton construction uses the sum Ent smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L101-L103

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

theorem GlobalTheory.ScalarNewton.sumEnt_smul {n : ℕ} (c : ℂ[X]) (W : Matrix (Fin n) (Fin n) ℂ[X]) :
    ∑ a, ∑ b, (c • W) a b = c * ∑ a, ∑ b, W a b := by sorry
