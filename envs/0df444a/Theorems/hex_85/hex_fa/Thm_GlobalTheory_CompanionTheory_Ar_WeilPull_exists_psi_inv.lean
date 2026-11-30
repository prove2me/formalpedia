-- Prove2me | Theorems.hex_85.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_WeilPull_exists_psi_inv
-- name    : GlobalTheory.CompanionTheory.Ar.WeilPull.exists_psi_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:23:58.313881+00:00
-- url     : https://prove2.me/theorems/85fa2f95-729d-4c88-84ea-41e9c535e1bc
-- title:
--   Weil Pull: exists psi inv
-- statement:
--   The Weil Pull construction uses the exists psi inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WeilPairingPullbackIff.lean#L159-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WeilPairingPullbackIff.lean#L159-L183

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ca.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilPull
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)

theorem GlobalTheory.CompanionTheory.Ar.WeilPull.exists_psi_inv (σ : T₀.left ⟶ T.left) (h₁ : σ ≫ τ = 𝟙 _) (h₂ : τ ≫ σ = 𝟙 _) :
    ∃ ρ : (T₀ ⊗ G).left ⟶ (T ⊗ A).left, ρ ≫ (psiO hp τ hτ).left = 𝟙 _ ∧ (psiO hp τ hτ).left ≫ ρ = 𝟙 _ := by sorry
