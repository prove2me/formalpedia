-- Prove2me | Theorems.hex_4d.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Num_GenInt_vertAt_self_eq_intNum
-- name    : GlobalTheory.CompanionTheory.Ar.Num.GenInt.vertAt_self_eq_intNum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:01.312616+00:00
-- url     : https://prove2.me/theorems/4d462e35-72ee-5edb-8165-1af793ee7c18
-- title:
--   Gen Int: vert At self eq int Num
-- statement:
--   The Gen Int construction uses the vert At self eq int Num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LogIntegralEqGenericIntersection.lean#L147-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LogIntegralEqGenericIntersection.lean#L147-L178

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_af.hex_65.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralCongrSmul
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_8c.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FractionRingRingEquiv
import Definitions.hex_86.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FiniteVerticalRecursionStatement
import Definitions.hex_b9.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberLocalCycleStatement
import Definitions.hex_a5.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_UniformizerDivisorCycleNumberStatement
import Definitions.hex_4c.hex_56.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralEqGenericIntersection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.GenInt
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Num.GenInt.vertAt_self_eq_intNum (P : Ideal (MRing ι ℤ)) (D : ℕ) (hP : IsArithVar P (D + 1))
    (p : Nat.Primes) (b : Fin D → K → ℤ) :
    (vertAt p P (C ((p : ℕ) : ℤ)) (List.ofFn b) : ℝ) = (intNum ℚ (extTo ℚ P) b : ℝ) := by sorry
