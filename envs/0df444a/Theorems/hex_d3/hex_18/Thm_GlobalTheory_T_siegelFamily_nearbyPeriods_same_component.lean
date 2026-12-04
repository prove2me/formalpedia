-- Prove2me | Theorems.hex_d3.hex_18.Thm_GlobalTheory_T_siegelFamily_nearbyPeriods_same_component
-- name    : GlobalTheory.T.siegelFamily_nearbyPeriods_same_component
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:31:15.994033+00:00
-- url     : https://prove2.me/theorems/d318be46-c088-51a7-af0c-54abe94c4562
-- title:
--   T: siegel Family nearby Periods same component
-- statement:
--   The T construction uses the siegel Family nearby Periods same component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/SiegelFamilyNearbyPeriodsSameComponentStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/SiegelFamilyNearbyPeriodsSameComponentStatement.lean#L13-L14

import Mathlib
import Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyNearbyPeriodsSameComponent
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_8a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyNearbyPeriodsSameComponentStatement
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegelFamily_nearbyPeriods_same_component : Out.Laws → Out.Laws2 → ThetaUnifAV → ∀ (h k : ℕ) (K : Type) [Field K] (ζ : K) (σ : K →+* ℂ) (F : SFam h k ζ), 1 ≤ h → 3 ≤ k → Odd k → σ ζ = Complex.exp (-(2 * Real.pi * Complex.I) / k) → ∀ (τ₀ : Matrix (Fin h) (Fin h) ℂ) (p₀ : Sp ℂ ⟶ F.X), p₀ ≫ F.s = spMap σ → PtAt F.univ p₀ τ₀ → ∃ N ∈ nhds τ₀, ∀ τ ∈ N, ∀ p : Sp ℂ ⟶ F.X, p ≫ F.s = spMap σ → PtAt F.univ p τ → SameComp F.s σ p p₀ := by sorry
