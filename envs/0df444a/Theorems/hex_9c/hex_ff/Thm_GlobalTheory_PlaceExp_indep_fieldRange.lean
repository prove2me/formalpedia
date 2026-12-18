-- Prove2me | Theorems.hex_9c.hex_ff.Thm_GlobalTheory_PlaceExp_indep_fieldRange
-- name    : GlobalTheory.PlaceExp.indep_fieldRange
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:36:39.1247+00:00
-- url     : https://prove2.me/theorems/9cff1d48-f92d-543c-b5eb-b105dc82801e
-- title:
--   Place Exp: indep field Range
-- statement:
--   The Place Exp construction uses the indep field Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DefiniteFormReadingInjectiveLatticeIntegralForms.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DefiniteFormReadingInjectiveLatticeIntegralForms.lean#L67-L77

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_1d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmT4OfRootsInField
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesIntegralFormsEqSpanDedekindCoefRingStatement
import Definitions.hex_a2.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentComplexOfSubfieldCoeffLatticeStatement
import Definitions.hex_08.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefiniteFormReadingInjectiveLatticeIntegralForms
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.FWT IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.ConjTwist GlobalTheory.ChoiceRead
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open Formalism.L2.Host (embLL0)
open Formalism.IndefR.RecTie (Used0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory.PlaceRead
open GlobalTheory.HeightCounting.Up (PrN)
noncomputable section
open GlobalTheory GlobalTheory.PlaceExp
variable {R K E V A : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Field E] [Algebra R E]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] [AddCommGroup A] [Module ℂ A]

theorem GlobalTheory.PlaceExp.indep_fieldRange {e : K →+* ℂ} (g : V →ₛₗ[e] A) (hg : Function.Injective g) {I : Type} {v : I → V}
    (hv : LinearIndependent K v) : LinearIndependent e.fieldRange fun i => g (v i) := by sorry
