-- Prove2me | Theorems.hex_72.hex_d3.Thm_GlobalTheory_T_theta_sum_tensor_product
-- name    : GlobalTheory.T.theta_sum_tensor_product
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:15:54.981217+00:00
-- url     : https://prove2.me/theorems/72d3c602-52ed-5f71-aaa2-c9d497ebde68
-- title:
--   T: theta sum tensor product
-- statement:
--   The T construction uses the theta sum tensor product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RemovableLogGrowthSingularityStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RemovableLogGrowthSingularityStatement.lean#L7-L8

import Mathlib
import Definitions.hex_64.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularity
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_d4.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_sum_tensor_product : ∀ (F : Type) [Field F] [NumberField F] [Invertible (2 : AdeleRing (𝓞 F) F)] (κ κ' : Type) [Fintype κ] [Fintype κ'], ∀ φ₁ ∈ schA F κ, ∀ φ₂ ∈ schA F κ', boxFun φ₁ φ₂ ∈ schA F (κ ⊕ κ') ∧ thetaSum F (boxFun φ₁ φ₂) = thetaSum F φ₁ * thetaSum F φ₂ := by sorry
