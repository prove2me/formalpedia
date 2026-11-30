-- Prove2me | Theorems.hex_79.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Num_dim_lt_of_two_drops
-- name    : GlobalTheory.CompanionTheory.Ar.Num.dim_lt_of_two_drops
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:45:59.006305+00:00
-- url     : https://prove2.me/theorems/79a5c1c0-b27a-4c7d-9d0d-6983bc1154b4
-- title:
--   Num: dim lt of two drops
-- statement:
--   The Num construction uses the dim lt of two drops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/VerticalNumberZeroOfHorizontal.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/VerticalNumberZeroOfHorizontal.lean#L33-L54

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_bc.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberZeroOfHorizontal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.dim_lt_of_two_drops {a b : WithBot ℕ∞} {n : ℕ} (h₁ : a + 1 ≤ b)
    (h₂ : b + 1 ≤ ((n + 1 : ℕ) : WithBot ℕ∞)) : a < (n : WithBot ℕ∞) := by sorry
