-- Prove2me | Theorems.hex_a3.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_SncCpt_snc_params
-- name    : GlobalTheory.CompanionTheory.Ar.SncCpt.snc_params
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:20:14.050532+00:00
-- url     : https://prove2.me/theorems/a30ab13e-a151-5e5c-b81b-ef80213e8737
-- title:
--   Snc Cpt: snc params
-- statement:
--   The Snc Cpt construction uses the snc params property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTorusStableSncCharts.lean#L77-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTorusStableSncCharts.lean#L77-L350

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_5a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionRegularLocalRingStatement
import Definitions.hex_4b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCoverAndCone
import Definitions.hex_8e.hex_6f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_AnChart
import Definitions.hex_d0.hex_2b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LocTransfer
import Definitions.hex_d1.hex_1f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLocA
import Definitions.hex_4d.hex_41.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineMultihomogClassify
import Definitions.hex_04.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterAlgRes
import Definitions.hex_db.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterMinor
import Definitions.hex_56.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RationalRelationInChartIdealStatement
import Definitions.hex_d5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartIdealLocalizationMapStatement
import Definitions.hex_6b.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseElementFormStatement
import Definitions.hex_65.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerDifferentialsSpanLocalStatement
import Definitions.hex_a1.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularLocalChartCoordsStatement
import Definitions.hex_37.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTorusTranslatesCoverStatement
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBis
import Definitions.hex_69.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTorusStableSncCharts
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncCpt
open ReciprocityTheory.AnForm.R (locRing locPt ptIdeal renPt renC renR zeroSet)

theorem GlobalTheory.CompanionTheory.Ar.SncCpt.snc_params : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, J k) → Ω) (n : ℕ) (bd : Ideal (MRing J)),
    ReciprocityTheory.AnForm.R.IsMultiHomogIdeal (pC (mCoordIdeal y)) → Cmp.IsSncModel y n bd →
    ∀ (c : (k : K) → J k) (w : (Σ k, J k) → ℂ), w ∈ mcPts (mCoordIdeal y) → (∀ k, w ⟨k, c k⟩ ≠ 0) →
    [IsLocalRing (locRing (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c) (renPt (ReciprocityTheory.AnForm.R.affCoord c w)))] →
    [IsNoetherianRing (locRing (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c) (renPt (ReciprocityTheory.AnForm.R.affCoord c w)))] →
    ∃ (a : ℕ) (r : Fin n → MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ)
      (h : MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ), a ≤ n ∧
      Ideal.span (Set.range fun i => algebraMap _ (locRing (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c)
        (renPt (ReciprocityTheory.AnForm.R.affCoord c w))) (r i)) =
        Ideal.map (algebraMap _ (locRing (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c) (renPt (ReciprocityTheory.AnForm.R.affCoord c w))))
          (ptIdeal (renPt (ReciprocityTheory.AnForm.R.affCoord c w))) ∧
      (∀ i, eval (renPt (ReciprocityTheory.AnForm.R.affCoord c w)) (r i) = 0) ∧
      eval (renPt (ReciprocityTheory.AnForm.R.affCoord c w)) h ≠ 0 ∧
      ∀ v ∈ zeroSet (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c), eval v h ≠ 0 →
        ((fun q => v (Fintype.equivFin (Σ k, J k) q)) ∈ mcPts (mCoordIdeal y) ∩ mcPts bd ↔
          ∃ i : Fin n, (i : ℕ) < a ∧ eval v (r i) = 0) := by sorry
