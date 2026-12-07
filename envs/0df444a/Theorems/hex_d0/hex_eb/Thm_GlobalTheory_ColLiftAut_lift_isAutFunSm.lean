-- Prove2me | Theorems.hex_d0.hex_eb.Thm_GlobalTheory_ColLiftAut_lift_isAutFunSm
-- name    : GlobalTheory.ColLiftAut.lift_isAutFunSm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:19:14.633809+00:00
-- url     : https://prove2.me/theorems/d0ebd6cc-6fd9-5970-a173-b82c34fa3e6b
-- title:
--   Col Lift Aut: lift is Aut Fun Sm
-- statement:
--   The Col Lift Aut construction uses the lift is Aut Fun Sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VerticalThetaLevelSecond.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VerticalThetaLevelSecond.lean#L68-L76

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_01.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousDefiniteThetaIntegralVectorForm
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_be.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionOpenStabilizerStatement
import Definitions.hex_6f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralConvergentDefiniteStatement
import Definitions.hex_1d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralMeasurableDefiniteStatement
import Definitions.hex_a3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralUnfoldingDefiniteStatement
import Definitions.hex_6d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VerticalThetaLevelSecond
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ColLiftAut
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {Φ : WO S T → ℂ}

theorem GlobalTheory.ColLiftAut.lift_isAutFunSm (θ : InfFam D) (hP : GlobalTheory.FunPr.Hypotheses₂) (hW : IsWeilDatumO ψ S T χS χT om) (hθ : IsInfFam θ)
    (hΦ : IsThetaFunO ψ S T Φ) (hS : ∀ τ, (gramAt D S τ).PosDef) (hT : ∀ τ, (gramAt D T τ).PosDef)
    {ν : Measure (GA D S)} {𝓕 : Set (GA D S)} (hν : ν.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ S) 𝓕 ν)
    {φ : GA D S → ℂ} (hφ : IsAutFunSm θ S φ) :
    IsAutFunSm θ T fun h : GA D T => ∫ g in 𝓕, thetaKO om g h Φ * φ g ∂ν := by sorry
