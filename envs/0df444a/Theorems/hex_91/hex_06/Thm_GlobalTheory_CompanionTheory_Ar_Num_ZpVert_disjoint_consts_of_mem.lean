-- Prove2me | Theorems.hex_91.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpVert_disjoint_consts_of_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Num.ZpVert.disjoint_consts_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:27:18.590817+00:00
-- url     : https://prove2.me/theorems/9106eb65-4011-5b2a-ab84-658ca7f7f361
-- title:
--   Zp Vert: disjoint consts of mem
-- statement:
--   The Zp Vert construction uses the disjoint consts of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/VerticalNumberLocalCycle.lean#L65-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/VerticalNumberLocalCycle.lean#L65-L77

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_56.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IntersectionNumberFieldEquiv
import Definitions.hex_f0.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivCycleMapLocalisation
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_fd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberZeroOfHorizontalStatement
import Definitions.hex_70.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberLocalCycle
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.ZpVert
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} {ι : K → Type}

theorem GlobalTheory.CompanionTheory.Ar.Num.ZpVert.disjoint_consts_of_mem (p : Nat.Primes) {W : Ideal (MRing ι ℤ)} (hW : W.IsPrime)
    (hp : (C ((p : ℕ) : ℤ) : MRing ι ℤ) ∈ W) :
    Disjoint (ZpModel.consts ι p : Set (MRing ι ℤ)) (W : Set (MRing ι ℤ)) := by sorry
