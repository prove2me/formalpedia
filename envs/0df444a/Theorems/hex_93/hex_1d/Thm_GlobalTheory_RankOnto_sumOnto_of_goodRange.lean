-- Prove2me | Theorems.hex_93.hex_1d.Thm_GlobalTheory_RankOnto_sumOnto_of_goodRange
-- name    : GlobalTheory.RankOnto.sumOnto_of_goodRange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:25:54.049785+00:00
-- url     : https://prove2.me/theorems/931d39a3-0e96-5101-adea-be68cbf39f85
-- title:
--   Rank Onto: sum Onto of good Range
-- statement:
--   The Rank Onto construction uses the sum Onto of good Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodFormsClassSumsOfProjectedLiftRange.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodFormsClassSumsOfProjectedLiftRange.lean#L19-L29

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_8b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodFormReadingEqGoodModelVectorEvaluationStatement
import Definitions.hex_f0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodTypeFormReadingRightTranslateLiftStatement
import Definitions.hex_c0.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodModelVectorEqClassSumBaseLevelStatement
import Definitions.hex_26.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodFormsClassSumsOfProjectedLiftRange
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_79.Thm_GlobalTheory_CovTop_Deep_Good_rd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.RankOnto

theorem GlobalTheory.RankOnto.sumOnto_of_goodRange : ∀ (D : D7) (X : RealSide D) (E : IntegralHeckeForms.XD D) (Y : SerSide X E), (∀ j t, GlobalTheory.IndefiniteRowSideFullHecke.ThetaTranslateSize.GoodRangeAt X.R.toRealDat j t) → ∀ i, BaseTup Y i → SumOnto Y.Z.rd i := by sorry
