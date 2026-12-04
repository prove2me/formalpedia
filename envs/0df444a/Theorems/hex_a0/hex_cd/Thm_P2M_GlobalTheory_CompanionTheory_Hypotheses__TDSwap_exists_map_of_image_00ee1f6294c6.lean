-- Prove2me | Theorems.hex_a0.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_exists_map_of_image_00ee1f6294c6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_exists_map_of_image_00ee1f6294c6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:16:26.663674+00:00
-- url     : https://prove2.me/theorems/a0cd3e9e-1841-519c-a95c-645940e89535
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TDSwap exists map of image 00ee1f6294c6: P2 M Global Theory Companion Theory Hypotheses  TDSwap exists map of image 00ee1f6294c6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TDSwap exists map of image 00ee1f6294c6 construction uses the P2 M Global Theory Companion Theory Hypotheses  TDSwap exists map of image 00ee1f6294c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EqOfSubsingletonStep.lean#L151-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EqOfSubsingletonStep.lean#L151-L312

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_a9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalJacquetSubquotientAtMostOneNonemptyBlock
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducible
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_5a.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqOfSubsingletonStep
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL.SupportUnique
variable {G H V Y Y' W₀ W₁ : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Y'] [Module ℂ Y'] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_exists_map_of_image_00ee1f6294c6 (ψ : H →* G) {A : Representation ℂ H W₀} {B : Representation ℂ H W₁}
    (hB : B.IsIrreducible) (hAB : ¬ IsSubquotient B A) {μ : Representation ℂ G V} {τ : Representation ℂ G Y}
    {ρ : Representation ℂ G Y'} (hτ : τ.IsIrreducible) (hρ : ρ.IsIrreducible)
    (X : Subrepresentation μ) (a : X.toRepresentation.Equiv τ) (q : μ.IntertwiningMap ρ)
    (hqs : Function.Surjective q) (hq : ∀ v, q v = 0 ↔ v ∈ X.toSubmodule)
    (hBτ : IsSubquotient B (τ.comp ψ : Representation ℂ H Y))
    (ι₀ : A.IntertwiningMap (μ.comp ψ)) (hι₀ : ι₀ ≠ 0)
    (hdec : ∀ g, ∃ (h : H) (g' : G), g = ψ h * g' ∧ ∀ x, ψ x * g' = g' * ψ x) :
    ∃ (φ : μ.IntertwiningMap τ) (v : V), φ v ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TDSwap».«exists_map_of_image» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_exists_map_of_image_00ee1f6294c6
