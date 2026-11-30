-- Prove2me | Theorems.hex_90.hex_2a.Thm_GlobalTheory_T_dualWeyl_eq_evalAt_one_smul_extremal_of_rowWeight
-- name    : GlobalTheory.T.dualWeyl_eq_evalAt_one_smul_extremal_of_rowWeight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:23:32.388876+00:00
-- url     : https://prove2.me/theorems/902a4726-3f31-56c3-9b16-a01bfa313eac
-- title:
--   T: dual Weyl eq eval At one smul extremal of row Weight
-- statement:
--   The T construction uses the dual Weyl eq eval At one smul extremal of row Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylEqEvalAtOneSmulExtremalOfRowWeightStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylEqEvalAtOneSmulExtremalOfRowWeightStatement.lean#L7-L8

import Mathlib
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_c7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeightStatement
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

theorem GlobalTheory.T.dualWeyl_eq_evalAt_one_smul_extremal_of_rowWeight : ∀ (K : Type) [Field K] [Infinite K] (N : ℕ) (la : Fin N → ℕ), Antitone la → ∀ f ∈ nabla la K, IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.rowW N N) f la → f = evalAt 1 f • extremal la K := by sorry
