-- Prove2me | Theorems.hex_71.hex_3d.Thm_GlobalTheory_Chain_LiftReg_tame_deriv
-- name    : GlobalTheory.Chain.LiftReg.tame_deriv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:22:46.771479+00:00
-- url     : https://prove2.me/theorems/713db074-9a6c-5a10-a35a-a43de00b82ae
-- title:
--   Lift Reg: tame deriv
-- statement:
--   The Lift Reg construction uses the tame deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TameOfHeisDer.lean#L208-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TameOfHeisDer.lean#L208-L231

import Mathlib
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RapidDecayLift
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPointStatement
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_c6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOfHeisDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.Grow GlobalTheory.Size GlobalTheory.Mem.AutSpace GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift
open scoped ENNReal NNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.LiftReg
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}
variable {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D}
variable {χS χT : (AE D)ˣ →* Circle} {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}

theorem GlobalTheory.Chain.LiftReg.tame_deriv (h : GlobalTheory.FockCompare.Chart θ σ) (hω : IsWeilDatumO ψ V W χS χT ω) (γ : ℝ → GA D V × GA D W)
    (h1 : Continuous γ) (h2 : ∀ s t, γ (s + t) = γ s * γ t) (h3 : ∀ t, (γ t).1 ∈ GinfC V ∧ (γ t).2 ∈ GinfC W)
    (Y : Matrix (Ix V W) (Ix V W) ℂ) (h4 : ∀ k l, HasDerivAt (fun t => mM θ V W (γ t) k l) (Y k l) 0) :
    Tame ψ θ LinearMap.id 2 (fun f z => deriv (fun t : ℝ => ω (γ t) f z) 0) ∧
      ∀ f, IsThetaFunO ψ V W f → ∀ p w, HasDerivAt (fun t => ω (p * γ t) f w)
        (ω p (fun z => deriv (fun t : ℝ => ω (γ t) f z) 0) w) 0 := by sorry
