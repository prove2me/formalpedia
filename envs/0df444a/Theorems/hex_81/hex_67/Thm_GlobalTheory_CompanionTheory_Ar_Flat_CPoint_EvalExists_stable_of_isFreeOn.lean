-- Prove2me | Theorems.hex_81.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_stable_of_isFreeOn
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.stable_of_isFreeOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:19:39.781165+00:00
-- url     : https://prove2.me/theorems/81673177-cea7-5944-b805-4768c4e26c47
-- title:
--   Eval Exists: stable of is Free On
-- statement:
--   The Eval Exists construction uses the stable of is Free On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeExtendScalars.lean#L173-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeExtendScalars.lean#L173-L194

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_81.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists

theorem GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.stable_of_isFreeOn {E K V A : Type} [Field E] [NumberField E] [CommRing A] [Field K] [Algebra A K]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V] {ρ : 𝓞 E →+* Module.End K V}
    {X : Submodule A V} {N : ℕ} {t : Fin N → V} (h : HT.IsFreeOn ρ X t) (a : 𝓞 E) :
    ∀ x ∈ X, ρ a x ∈ X := by sorry
