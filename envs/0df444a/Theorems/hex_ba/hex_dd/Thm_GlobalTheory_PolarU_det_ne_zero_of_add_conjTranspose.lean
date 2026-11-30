-- Prove2me | Theorems.hex_ba.hex_dd.Thm_GlobalTheory_PolarU_det_ne_zero_of_add_conjTranspose
-- name    : GlobalTheory.PolarU.det_ne_zero_of_add_conjTranspose
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:17:07.03892+00:00
-- url     : https://prove2.me/theorems/baddb395-e098-5f0e-b6c0-bbfdfabd34f5
-- title:
--   Polar U: det ne zero of add conj Transpose
-- statement:
--   The Polar U construction uses the det ne zero of add conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetAdSqEigenvectorMatrixUnitPNeZero.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetAdSqEigenvectorMatrixUnitPNeZero.lean#L11-L33

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_40.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetAdSqEigenvectorMatrixUnitPNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open GlobalTheory GlobalTheory.PolarU
open scoped ComplexOrder

theorem GlobalTheory.PolarU.det_ne_zero_of_add_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (h : P + Pᴴ = (2 : ℂ) • (1 : Matrix n n ℂ)) : P.det ≠ 0 := by sorry
