-- Prove2me | Theorems.hex_a5.hex_d9.Thm_GlobalTheory_T_dualWeyl_extremal_reproducing_normSq_one
-- name    : GlobalTheory.T.dualWeyl_extremal_reproducing_normSq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:23:23.62607+00:00
-- url     : https://prove2.me/theorems/a5d9d6cf-61b4-53e4-a9e4-03269265a49f
-- title:
--   T: dual Weyl extremal reproducing norm Sq one
-- statement:
--   The T construction uses the dual Weyl extremal reproducing norm Sq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylExtremalReproducingNormSqOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylExtremalReproducingNormSqOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylExtremalReproducingNormSqOne
import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_fc.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylExtremalReproducingNormSqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dualWeyl_extremal_reproducing_normSq_one : ∀ (N : ℕ) (la : Fin N → ℕ), Antitone la → (∀ f ∈ nabla la ℂ, form la f (extremal la ℂ) = evalAt 1 f) ∧ normSq la (extremal la ℂ) = 1 := by sorry
