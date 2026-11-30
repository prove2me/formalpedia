-- Prove2me | Theorems.hex_63.hex_de.Thm_GlobalTheory_Ker_TorusMean_integral_eq_mean
-- name    : GlobalTheory.Ker.TorusMean.integral_eq_mean
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:18:01.897132+00:00
-- url     : https://prove2.me/theorems/63de58ee-9b3c-5c51-ac97-3a6495d2b7fc
-- title:
--   Torus Mean: integral eq mean
-- statement:
--   The Torus Mean construction uses the integral eq mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaInnerProductEqRealTorusMean.lean#L109-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaInnerProductEqRealTorusMean.lean#L109-L239

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompactStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_2a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaInnerProductEqRealTorusMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.TorusMean
open Pointwise
variable {G V : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  (p : G →+ V) (R : V →+ G) (U : AddSubgroup G)
variable {p R U}
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace V] [BorelSpace V]

theorem GlobalTheory.Ker.TorusMean.integral_eq_mean [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V] (hp : Continuous p)
    (hR : Continuous R) (hpR : ∀ v, p (R v) = v) (hU : IsCompact (U : Set G))
    (hO : IsOpen (tube p R U : Set G)) (μ : Measure G) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]
    (Γ : AddSubgroup G) [Countable Γ] (L : AddSubgroup V)
    (hL : ∀ v, v ∈ L ↔ ∃ γ ∈ Γ, γ ∈ tube p R U ∧ p γ = v) (hcov : ∀ w, ∃ γ ∈ Γ, γ + w ∈ tube p R U)
    (hinj : ∀ γ ∈ Γ, γ ∈ U → γ = 0) {𝓕 : Set G} (h𝓕 : IsAddFundamentalDomain Γ 𝓕 μ) (h1 : μ 𝓕 = 1)
    {Fd : Set V} (hFd : IsAddFundamentalDomain L Fd ν) {h : G → ℂ} (hc : Continuous h)
    (hΓ : ∀ γ ∈ Γ, ∀ w, h (γ + w) = h w) (hhU : ∀ u ∈ U, ∀ w, h (w + u) = h w) :
    ∫ w in 𝓕, h w ∂μ = ((ν Fd).toReal : ℂ)⁻¹ * ∫ v in Fd, h (R v) ∂ν := by sorry
