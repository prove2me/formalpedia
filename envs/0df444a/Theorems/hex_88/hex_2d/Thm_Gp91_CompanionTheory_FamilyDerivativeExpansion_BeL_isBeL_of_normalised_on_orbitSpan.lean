-- Prove2me | Theorems.hex_88.hex_2d.Thm_Gp91_CompanionTheory_FamilyDerivativeExpansion_BeL_isBeL_of_normalised_on_orbitSpan
-- name    : Gp91.CompanionTheory.FamilyDerivativeExpansion.BeL.isBeL_of_normalised_on_orbitSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:28:27.108841+00:00
-- url     : https://prove2.me/theorems/882d997d-bc32-58f2-abb5-8a0321d3dcac
-- title:
--   Be L: is Be L of normalised on orbit Span
-- statement:
--   The Be L construction uses the is Be L of normalised on orbit Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselGapExistsFunctional.lean#L47-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselGapExistsFunctional.lean#L47-L100

import Mathlib
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_d2.hex_df.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimate
import Definitions.hex_69.hex_4c.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapIntegrabilityStatement
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_2b.hex_f6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapExistsFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.CompanionTheory Gp91.CompanionTheory.FamilyDerivativeExpansion Gp91.CompanionTheory.FamilyDerivativeExpansion.BeL

theorem Gp91.CompanionTheory.FamilyDerivativeExpansion.BeL.isBeL_of_normalised_on_orbitSpan : HypsG → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (R : Rep k r) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (u : ℕ → ℝ) (μW μN μG νq : Measure (Formalism.QuantumDeterminants.Mt k r)) (w₀ : R.H) (l : R.H → Wp), R.IsDG ε mu → Formalism.QuantumDeterminants.GapAtLeast ε mu h → GapOK k r h → SideG k r z π u μW μN μG νq → PI.UpqRep.IsLowUnitH k r ε mu R.σ w₀ → IsBes R z π l → (∀ x ∈ DDsp R.σ w₀, ∀ y ∈ DDsp R.σ w₀, be z Formalism.QuantumDeterminants.cStd π R.σ μW μN x y = (innerSL ℂ (l y)).smulRight (l x)) → IsBeL R z π μW μN l := by sorry
