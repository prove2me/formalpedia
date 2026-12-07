-- Prove2me | Theorems.hex_b0.hex_12.Thm_GlobalTheory_SpecSpan_series_sum
-- name    : GlobalTheory.SpecSpan.series_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:56:28.429079+00:00
-- url     : https://prove2.me/theorems/b0122822-0268-541f-9b64-9901536279be
-- title:
--   Spec Span: series sum
-- statement:
--   The Spec Span construction uses the series sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedSeriesSpecialisedUniversalDatumMemSpan.lean#L22-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedSeriesSpecialisedUniversalDatumMemSpan.lean#L22-L46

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open Classical

theorem GlobalTheory.SpecSpan.series_sum {D : D7} {S T : HSp D} (B : Base S T) (hB : B.Good) (ω : PairRep S T) {τs : Type} (s : Finset τs)
    (c : τs → ℂ) (f : τs → WO S T → ℂ) (hf : ∀ τ, IsThetaFunO B.F.ψ S T (f τ)) (h : GA D S) (P : PolF D T.rank S.rank) :
    series B.F ω (∑ τ ∈ s, c τ • f τ) h P = ∑ τ ∈ s, c τ • series B.F ω (f τ) h P := by sorry
