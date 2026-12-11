-- Prove2me | Theorems.hex_6d.hex_ee.Thm_GlobalTheory_AdForm_RatMove_move_rat
-- name    : GlobalTheory.AdForm.RatMove.move_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T16:33:54.341861+00:00
-- url     : https://prove2.me/theorems/6dee07e1-d853-50ab-9771-9382cadcf586
-- title:
--   Rat Move: move rat
-- statement:
--   The Rat Move construction uses the move rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MoveRationalInvariant.lean#L234-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MoveRationalInvariant.lean#L234-L288

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_7a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairAlongChainStatement
import Definitions.hex_97.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSource
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLaws
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveRationalInvariant
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.RatMove
variable {D : D7}
open scoped ComplexOrder

theorem GlobalTheory.AdForm.RatMove.move_rat {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {a b : ℕ} (hS : S.rank = a) (hT : T.rank = b)
    {δ : ℂ} {sc : ℝ} (hp : StdPair θ S T δ sc ψ) {μ : (AE D)ˣ →* Circle} {om : Om S T} (hom : IsWeilDatumO ψ S T μ μ om)
    (e : D.what₂.Tau → ℤ) (he : ∀ τ, HasInfExp D μ τ (e τ)) {f : WO S T → ℂ} (hf : IsHol θ S T ψ f)
    {cc : Ideal (𝓞 D.host.K)} {δ' : ℂ} (B : Formalism.L2.Ker.Base D cc δ') (hc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc)
    (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ') (c₀ : ℂ) {g : GA D S} {h : GA D T} (hg : g ∈ GfC S) (hh : h ∈ GfC T)
    (H : ∀ N N', Moves S hS g N → Moves T hT h N' → ∀ x y, IsDetRoot S g x → IsDetRoot T h y →
      xiN θ S T hS hT δ sc (om (g, h) f) = fun z => c₀ * (μ x : ℂ)⁻¹ * (μ y : ℂ) * B.thMoved a b N N' z)
    {r : GA D S} {r' : GA D T} (hr : IsRatFin S r) (hr' : IsRatFin T r') :
    ∀ N N', Moves S hS (r * g) N → Moves T hT (r' * h) N' → ∀ x y, IsDetRoot S (r * g) x → IsDetRoot T (r' * h) y →
      xiN θ S T hS hT δ sc (om (r * g, r' * h) f) = fun z => c₀ * (μ x : ℂ)⁻¹ * (μ y : ℂ) * B.thMoved a b N N' z := by sorry
