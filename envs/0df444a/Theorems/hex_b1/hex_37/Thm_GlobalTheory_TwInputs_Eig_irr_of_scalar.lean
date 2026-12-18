-- Prove2me | Theorems.hex_b1.hex_37.Thm_GlobalTheory_TwInputs_Eig_irr_of_scalar
-- name    : GlobalTheory.TwInputs.Eig.irr_of_scalar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T09:07:46.092252+00:00
-- url     : https://prove2.me/theorems/b13766c2-bf6f-5128-8790-c8bd01a78489
-- title:
--   Eig: irr of scalar
-- statement:
--   The Eig construction uses the irr of scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjEqOfNormalises.lean#L28-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjEqOfNormalises.lean#L28-L137

import Mathlib
import Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRowHeckeOfOcc
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsotypicRowLocalSplitExists
import Definitions.hex_59.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteTypeSpannedBySplitPlaceLocalComponent
import Definitions.hex_bb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameBlockTypeAtSplitPlace
import Definitions.hex_a9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalReciprocityUnramifiedSpherical
import Definitions.hex_dc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedVectorsNeBotOfMemSumIntertwiningRanges
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsParamFunVIffIsSysParamDOfLevel
import Definitions.hex_09.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatakeGLOfHasSatakeParametersPrincipalSeries
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_d4.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RootsOfUnityRingLeWittIntegers
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowSetFinite
import Definitions.hex_89.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjEqOfNormalises
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Eig
open GlobalTheory.SphLabelOps
variable {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.TwInputs.Eig.irr_of_scalar (ρ : G →* Module.End ℂ M) (S : Submodule ℂ M) (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S)
    (hirr : ∀ S' : Submodule ℂ M, S' ≤ S → (∀ g, ∀ x ∈ S', ρ g x ∈ S') → S' = ⊥ ∨ S' = S)
    (K Loc : Subgroup G) (hK : K ≤ Loc) (Away : Set G) (hdec : ∀ g, ∃ a ∈ Loc, ∃ b ∈ Away, g = a * b)
    (hcomm : ∀ a ∈ Loc, ∀ b ∈ Away, a * b = b * a)
    (R : G → Finset G) (hR : ∀ a ∈ Loc, Reps K a (R a)) {x : M} (hx : x ∈ S) (hxK : ∀ k ∈ K, ρ k x = x)
    (hc : ∀ a ∈ Loc, ∃ c : ℂ, ∑ γ ∈ R a, ρ γ x = c • x) (W' : Submodule ℂ M)
    (hle : W' ≤ Submodule.span ℂ {y | ∃ a ∈ Loc, y = ρ a x}) (hst : ∀ a ∈ Loc, ∀ y ∈ W', ρ a y ∈ W') :
    W' = ⊥ ∨ W' = Submodule.span ℂ {y | ∃ a ∈ Loc, y = ρ a x} := by sorry
