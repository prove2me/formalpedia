-- Prove2me | Theorems.hex_d0.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothMan_nonempty_algRes
-- name    : GlobalTheory.CompanionTheory.Ar.PB.SmoothMan.nonempty_algRes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:53.284724+00:00
-- url     : https://prove2.me/theorems/d057b69f-444b-5db3-87f0-d614e53c1e30
-- title:
--   Smooth Man: nonempty alg Res
-- statement:
--   The Smooth Man construction uses the nonempty alg Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsAnalyticLogResolution.lean#L255-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsAnalyticLogResolution.lean#L255-L324

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_04.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterAlgRes
import Definitions.hex_03.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterPCProof
import Definitions.hex_d0.hex_2b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LocTransfer
import Definitions.hex_79.hex_e8.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartB
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_0c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCompactEmbedded
import Definitions.hex_d4.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionTransitionPolynomial
import Definitions.hex_4b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCoverAndCone
import Definitions.hex_6f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionLocalChartPolynomial
import Definitions.hex_db.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionRegularLocalRing
import Definitions.hex_4f.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStandardSmoothLocalization
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_91.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAnalyticLogResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SmoothMan
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct KaehlerDifferential
open GlobalTheory.CompanionTheory.Ar.Cmp.SncRes

theorem GlobalTheory.CompanionTheory.Ar.PB.SmoothMan.nonempty_algRes (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (y : (Σ k, ι k) → Ω) (e : ℕ) (hP : IsArithVar (mCoordIdeal y) (e + 1))
    (hsm : SmoothGenericFibreM y) :
    Nonempty (ReciprocityTheory.AnForm.R.AlgRes ι (pC (mCoordIdeal y)) ⊤ e) := by sorry
