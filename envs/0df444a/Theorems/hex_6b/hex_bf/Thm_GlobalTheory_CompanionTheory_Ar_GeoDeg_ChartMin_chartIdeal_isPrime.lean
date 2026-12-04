-- Prove2me | Theorems.hex_6b.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_ChartMin_chartIdeal_isPrime
-- name    : GlobalTheory.CompanionTheory.Ar.GeoDeg.ChartMin.chartIdeal_isPrime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:25:52.952276+00:00
-- url     : https://prove2.me/theorems/6bbff23f-0840-584a-82f2-28097ff65b72
-- title:
--   Chart Min: chart Ideal is Prime
-- statement:
--   The Chart Min construction uses the chart Ideal is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultihomogPrimeMemDivisorSupport.lean#L30-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultihomogPrimeMemDivisorSupport.lean#L30-L49

import Mathlib
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Definitions.hex_35.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultihomogPrimeMemDivisorSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing GlobalTheory.CompanionTheory.Ar.GeoDeg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoDeg GlobalTheory.CompanionTheory.Ar.GeoDeg.ChartMin
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)] {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.Ar.GeoDeg.ChartMin.chartIdeal_isPrime (w : (Σ k, J k) → K) {c : ∀ k, J k} (hc : ∀ k, w ⟨k, c k⟩ ≠ 0)
    {U : Ideal (MRing J)} (hVU : mCoordIdeal w ≤ U) (hU : U.IsPrime)
    (hXU : ∀ k, (X ⟨k, c k⟩ : MRing J) ∉ U) : (chartIdeal w c hc U).IsPrime := by sorry
