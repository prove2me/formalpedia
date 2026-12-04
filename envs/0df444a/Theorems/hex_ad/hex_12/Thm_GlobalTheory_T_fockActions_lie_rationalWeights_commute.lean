-- Prove2me | Theorems.hex_ad.hex_12.Thm_GlobalTheory_T_fockActions_lie_rationalWeights_commute
-- name    : GlobalTheory.T.fockActions_lie_rationalWeights_commute
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:18:30.30695+00:00
-- url     : https://prove2.me/theorems/ad1284b1-b58b-5cde-b0b1-9fd9d570e3de
-- title:
--   T: fock Actions lie rational Weights commute
-- statement:
--   The T construction uses the fock Actions lie rational Weights commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionsLieRationalWeightsCommuteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionsLieRationalWeightsCommuteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_70.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionsLieRationalWeightsCommute
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_4b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionsLieRationalWeightsCommuteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fockActions_lie_rationalWeights_commute : ∀ P Q R S : ℕ, IsLieAct (fockAct1 P Q R S) ∧ IsLieAct (fockAct2 P Q R S) ∧ (∀ v, v ∈ ⨆ μ : Ix P Q → ℚ, wtSub (fockAct1 P Q R S) μ) ∧ (∀ v, v ∈ ⨆ μ : Ix R S → ℚ, wtSub (fockAct2 P Q R S) μ) ∧ ∀ X Y f, fockAct1 P Q R S X (fockAct2 P Q R S Y f) = fockAct2 P Q R S Y (fockAct1 P Q R S X f) := by sorry
