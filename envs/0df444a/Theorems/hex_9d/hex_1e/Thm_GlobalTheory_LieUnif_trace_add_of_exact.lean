-- Prove2me | Theorems.hex_9d.hex_1e.Thm_GlobalTheory_LieUnif_trace_add_of_exact
-- name    : GlobalTheory.LieUnif.trace_add_of_exact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:22.11583+00:00
-- url     : https://prove2.me/theorems/9d1e59e9-54e6-5f26-a9c7-0decea3639b8
-- title:
--   Lie Unif: trace add of exact
-- statement:
--   The Lie Unif construction uses the trace add of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenericLieMultiplicitiesUniformisedGroup.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenericLieMultiplicitiesUniformisedGroup.lean#L19-L51

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_c4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieUnif
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre GlobalTheory.EigenSplit Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
open scoped CategoryTheory.Obj

theorem GlobalTheory.LieUnif.trace_add_of_exact {A M₀ M₁ M₂ : Type} [CommRing A] [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₂]
    [Module A M₀] [Module A M₁] [Module A M₂] [Module.Free A M₀] [Module.Free A M₁] [Module.Free A M₂]
    [Module.Finite A M₀] [Module.Finite A M₁] [Module.Finite A M₂]
    (i : M₀ →ₗ[A] M₁) (q : M₁ →ₗ[A] M₂) (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (f₀ : M₀ →ₗ[A] M₀) (f₁ : M₁ →ₗ[A] M₁) (f₂ : M₂ →ₗ[A] M₂)
    (h₀ : f₁ ∘ₗ i = i ∘ₗ f₀) (h₁ : q ∘ₗ f₁ = f₂ ∘ₗ q) :
    LinearMap.trace A M₁ f₁ = LinearMap.trace A M₀ f₀ + LinearMap.trace A M₂ f₂ := by sorry
