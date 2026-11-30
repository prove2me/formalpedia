-- Prove2me | Theorems.hex_d5.hex_36.Thm_RootFieldNumerics_polarization_coefficients_bound
-- name    : RootFieldNumerics.polarization_coefficients_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:59:35.4097+00:00
-- url     : https://prove2.me/theorems/d53696cf-d2eb-4416-bd0b-673cfac9f9e7
-- title:
--   Root Field Numerics: polarization coefficients bound
-- statement:
--   The Root Field Numerics construction uses the polarization coefficients bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/PolarizationCoefficientsBound.lean#L35-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/PolarizationCoefficientsBound.lean#L35-L68

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_04.hex_21.Def_Development_WeilBound_CoreStatements_FlagImmersions_PolarizationCoefficientsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics

theorem RootFieldNumerics.polarization_coefficients_bound : ∀ (J : Type) [Fintype J] [DecidableEq J] (d : ℕ) (Φ : MvPolynomial J ℝ →ₗ[ℝ] ℝ), ∃ Pl : MvPolynomial J ℝ, Pl.IsHomogeneous d ∧ (∀ c : J → ℝ, eval c Pl = Φ ((-∑ x, C (c x) * X x) ^ d)) ∧ (∀ m : J →₀ ℕ, m.degree = d → coeff m Pl = (-1) ^ d * (m.multinomial : ℝ) * Φ (monomial m 1)) ∧ ∀ m : J →₀ ℕ, m.degree = d → |Φ (monomial m 1)| ≤ |coeff m Pl| := by sorry
