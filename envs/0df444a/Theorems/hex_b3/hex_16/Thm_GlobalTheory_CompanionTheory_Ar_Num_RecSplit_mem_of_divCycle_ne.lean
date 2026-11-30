-- Prove2me | Theorems.hex_b3.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Num_RecSplit_mem_of_divCycle_ne
-- name    : GlobalTheory.CompanionTheory.Ar.Num.RecSplit.mem_of_divCycle_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:30:34.360133+00:00
-- url     : https://prove2.me/theorems/b316ab91-8a32-52f1-82f5-2fdaa7b27487
-- title:
--   Rec Split: mem of div Cycle ne
-- statement:
--   The Rec Split construction uses the mem of div Cycle ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FiniteVerticalRecursion.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FiniteVerticalRecursion.lean#L43-L46

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_4a.hex_43.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalDivisorGeometricNumberStatement
import Definitions.hex_be.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FiniteVerticalRecursion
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.RecSplit
variable {K : Type} {ι : K → Type}
variable [Fintype K] [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Num.RecSplit.mem_of_divCycle_ne (P : Ideal (MRing ι ℤ)) (s : MRing ι ℤ) (W : Ideal (MRing ι ℤ))
    (h : divCycle P s W ≠ 0) : W ∈ ReciprocityTheory.ChartRestriction.G.Geo.divSupp P s := by sorry
