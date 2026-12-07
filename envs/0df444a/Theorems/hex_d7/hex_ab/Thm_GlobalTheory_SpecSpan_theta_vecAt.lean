-- Prove2me | Theorems.hex_d7.hex_ab.Thm_GlobalTheory_SpecSpan_theta_vecAt
-- name    : GlobalTheory.SpecSpan.theta_vecAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:56:34.781312+00:00
-- url     : https://prove2.me/theorems/d7abe2c6-cd86-590e-b0b1-27c127e32c7d
-- title:
--   Spec Span: theta vec At
-- statement:
--   The Spec Span construction uses the theta vec At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedSeriesSpecialisedUniversalDatumMemSpan.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedSeriesSpecialisedUniversalDatumMemSpan.lean#L48-L50

import Mathlib
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemThPsiOfMemSpan
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGood
import Definitions.hex_84.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesIntegralSourceTranslationRightMulStatement
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_ee.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleConjugatePairPlacesEqOfTwistConditionAStatement
import Definitions.hex_13.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueCharacterTwistUniversalCharAtChosenPlaceStatement
import Definitions.hex_b8.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientRowsExteriorDetEqConstMulTopBlockDetStatement
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitCardResidueFieldOffExceptionalPlacesStatement
import Definitions.hex_d6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedSeriesSpecialisedUniversalDatumMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SpecSpan

theorem GlobalTheory.SpecSpan.theta_vecAt {D : D7} {S T : HSp D} {B : Base S T} (hB : B.Good) {Q : Finset (Pl D.host.E)} (hQ : B.admitted Q)
    (φ : ∀ PP : ↥Q, Matrix (Fin T.rank) (Fin S.rank) (kP PP.1) → ℂ) : IsThetaFunO B.F.ψ S T (B.vecAt Q φ) := by sorry
