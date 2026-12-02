-- Prove2me | Theorems.hex_bb.hex_dd.Thm_GlobalTheory_rpow_three_halves_sq_eq_cube
-- name    : GlobalTheory.rpow_three_halves_sq_eq_cube
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:53:39.941969+00:00
-- url     : https://prove2.me/theorems/bbddbeda-b643-4ce1-b08f-ee4b1dfe5b7c
-- title:
--   Global Theory: rpow three halves sq eq cube
-- statement:
--   The Global Theory construction uses the rpow three halves sq eq cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RhoNNormLeAndCasimirArith.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RhoNNormLeAndCasimirArith.lean#L9-L11

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_8e.hex_36.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HalfSumRootsStandard
import Definitions.hex_41.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RhoNNormLeAndCasimirArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory

theorem GlobalTheory.rpow_three_halves_sq_eq_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by sorry
