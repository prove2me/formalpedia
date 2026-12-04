-- Prove2me | Theorems.hex_7d.hex_52.Thm_GlobalTheory_Mem_LiftPolar_integral_mul_star_eq
-- name    : GlobalTheory.Mem.LiftPolar.integral_mul_star_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:56:29.173497+00:00
-- url     : https://prove2.me/theorems/7d528a58-5182-5081-b7b8-d69850c9e3c2
-- title:
--   Lift Polar: integral mul star eq
-- statement:
--   The Lift Polar construction uses the integral mul star eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaFunctionScalarProductPreservedIsometry.lean#L23-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaFunctionScalarProductPreservedIsometry.lean#L23-L52

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeisenbergInvariantMeanSquareForm
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_b8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionScalarProductPreservedIsometry
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftPolar

theorem GlobalTheory.Mem.LiftPolar.integral_mul_star_eq {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (Θ : Submodule ℂ (X → ℂ)) (hm : ∀ f ∈ Θ, Measurable f) (hb : ∀ f ∈ Θ, ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (M : Module.End ℂ (X → ℂ)) (hM : ∀ f ∈ Θ, M f ∈ Θ)
    (hn : ∀ f ∈ Θ, ∫⁻ x, ‖M f x‖ₑ ^ 2 ∂ν = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) (f f' : X → ℂ) (hf : f ∈ Θ) (hf' : f' ∈ Θ) :
    ∫ x, M f x * star (M f' x) ∂ν = ∫ x, f x * star (f' x) ∂ν := by sorry
