-- Prove2me | Theorems.hex_d0.hex_c5.Thm_GlobalTheory_FlipStart_Col_step_heq
-- name    : GlobalTheory.FlipStart.Col.step_heq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:31:45.087325+00:00
-- url     : https://prove2.me/theorems/d0c52f66-ee35-5f03-819e-b00fa9c0e672
-- title:
--   Col: step heq
-- statement:
--   The Col construction uses the step heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PathConvergenceDownChain.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PathConvergenceDownChain.lean#L28-L45

import Mathlib
import Definitions.hex_8a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsChainPols
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_19.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBplusNeZero
import Definitions.hex_bb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKORatLeftAndEigenRight
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_42.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathConvergenceDownChain
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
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
open GlobalTheory GlobalTheory.FlipStart GlobalTheory.FlipStart.Col
variable {D : D7}

theorem GlobalTheory.FlipStart.Col.step_heq {S S₀ T T₀ : HSp D} (hS : S = S₀) (hT : T = T₀)
    {ω : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {ω₀ : GA D S₀ × GA D T₀ →* Module.End ℂ (WO S₀ T₀ → ℂ)} (hω : HEq ω ω₀)
    {s : WO S T → ℂ} {s₀ : WO S₀ T₀ → ℂ} (hs : HEq s s₀)
    {μ : Measure (GA D T)} {μ₀ : Measure (GA D T₀)} (hμ : HEq μ μ₀) (hH : μ₀.IsHaarMeasure)
    {Fd : Set (GA D T)} {Fd₀ : Set (GA D T₀)} (h1 : IsFundamentalDomain (GQ T) Fd μ) (h2 : IsFundamentalDomain (GQ T₀) Fd₀ μ₀)
    {F : GA D T → ℂ} {F₀ : GA D T₀ → ℂ} (hF : HEq F F₀)
    (hinv : ∀ h, ∀ γ ∈ GQ T₀, ∀ g, thetaKO ω₀ h (γ * g) s₀ * F₀ (γ * g) = thetaKO ω₀ h g s₀ * F₀ g)
    (hint : ∀ h, IntegrableOn (fun g => thetaKO ω₀ h g s₀ * F₀ g) Fd₀ μ₀) :
    (∀ h, IntegrableOn (fun g => thetaKO ω h g s * F g) Fd μ) ∧
      HEq (fun h => ∫ g in Fd, thetaKO ω h g s * F g ∂μ) (Lift.liftInt μ₀ Fd₀ (thetaKO ω₀) s₀ F₀) := by sorry
