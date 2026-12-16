-- Prove2me | Theorems.hex_50.hex_7c.Thm_GlobalTheory_Unf_Contr_exchange
-- name    : GlobalTheory.Unf.Contr.exchange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:18:47.650621+00:00
-- url     : https://prove2.me/theorems/507c4568-e426-5d31-9dff-664a392e5189
-- title:
--   Contr: exchange
-- statement:
--   The Contr construction uses the exchange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleStepEqTwoThetaColumnLifts.lean#L95-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleStepEqTwoThetaColumnLifts.lean#L95-L132

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_f8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumProductCompatibilityStatement
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiContractedIsThetaFunEachVariaStatement
import Definitions.hex_bb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuousStatement
import Definitions.hex_13.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationRationalTranslateSubstitutionStatement
import Definitions.hex_95.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMovPair
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_8b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepEqTwoThetaColumnLifts
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.Contr
variable {D : D7}

theorem GlobalTheory.Unf.Contr.exchange {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ} {B : BesLev D (σ + 1)} {J : JacLev D (σ + 1)}
    {B' : BesLev D σ} (s₁ : StepBF ψ B J) (s₂ : StepFB ψ J B') (l : Link B B'.L B'.ζ)
    (vL : VolM D B'.L.rank J.W₀.rank) {φ : GA D B.A → ℂ} {Ξ₁ : WO B.V₀ J.W₀ → ℂ} {Ξ₂ : WO J.W₀ B'.V₀ → ℂ}
    (hφ : IsContAut B.A φ) (hΞ₁ : IsThetaFunO ψ B.V₀ J.W₀ Ξ₁) (hΞ₂ : IsThetaFunO ψ J.W₀ B'.V₀ Ξ₂)
    (h₁ : GA D J.W₀) (h₂ : GA D B'.A) :
    ∫ w in vL.𝓕, s₂.om₀ (h₁, B'.o.emb (h₂, 1)) Ξ₂ ((B'.o.resT J.W₀).symm (0, w)) *
        ∫ h₀ in B.vA.𝓕, φ h₀ * s₁.om₀ (B.o.emb (h₀, 1), h₁) Ξ₁ ((B.o.resS J.W₀).symm (0, l.κ J.W₀ w)) ∂B.vA.μ ∂vL.μ =
      ∫ h₀ in B.vA.𝓕, φ h₀ * ∫ w in vL.𝓕, s₂.om₀ (h₁, B'.o.emb (h₂, 1)) Ξ₂ ((B'.o.resT J.W₀).symm (0, w)) *
        s₁.om₀ (B.o.emb (h₀, 1), h₁) Ξ₁ ((B.o.resS J.W₀).symm (0, l.κ J.W₀ w)) ∂vL.μ ∂B.vA.μ := by sorry
